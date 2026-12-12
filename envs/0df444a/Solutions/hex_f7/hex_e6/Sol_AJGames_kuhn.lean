-- Prove2me | solution 1 for AJGames.kuhn
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T02:16:39.480684+00:00
-- url     : https://prove2.me/submissions/dfbc7057-9891-4107-af51-1acf61b68776

import Mathlib
import Definitions.hex_72.hex_0f.Def_AJGames_Behaviour

universe u

namespace AJGames

open scoped ENNReal

section KuhnHelpers

variable {A : Game.{u}}

theorem playOut_nil (β : BehStrategy A) (s : List A.M) :
    playOut β s [] = PMF.pure s := rfl

open Classical in
theorem playOut_cons (β : BehStrategy A) (s : List A.M) (r : A.M)
    (rs : List A.M) :
    playOut β s (r :: rs) =
    if A.lab r = Pl.O ∧ s ++ [r] ∈ A.pos then
      (β.next (s ++ [r])).bind fun o =>
        o.elim (PMF.pure (s ++ [r])) fun a => playOut β (s ++ [r] ++ [a]) rs
    else PMF.pure s := rfl

theorem prefix_snoc_cases {α : Type*} {u s : List α} {a : α} (h : u <+: s ++ [a]) :
    u <+: s ∨ u = s ++ [a] := by
  rcases h with ⟨w, hw⟩
  have hle : u.length ≤ s.length + 1 := by
    have := List.IsPrefix.length_le ⟨w, hw⟩
    simpa using this
  have hu : u = (s ++ [a]).take u.length := by
    rw [← hw]
    simp
  by_cases hlen : u.length ≤ s.length
  · left
    refine ⟨s.drop u.length, ?_⟩
    rw [hu, List.take_append_of_le_length hlen, List.length_take, min_eq_left hlen]
    exact List.take_append_drop _ _
  · right
    have hlen2 : u.length = s.length + 1 := by omega
    rw [hu, hlen2]
    simp

theorem ptm_snoc (s : List A.M) (x : A.M) (hx : A.lab x = Pl.O) :
    PlayerToMove A (s ++ [x]) := ⟨x, by simp, hx⟩

theorem playProb_snoc (β : BehStrategy A) (s : List A.M) (a : A.M) :
    playProb β (s ++ [a]) =
      playProb β s * (if A.lab a = Pl.P then β.next s (some a) else 1) := by
  show playProbRev β (s ++ [a]).reverse = playProbRev β s.reverse * _
  rw [List.reverse_append]
  simp [playProbRev]

theorem playProb_nil (β : BehStrategy A) : playProb β [] = 1 := rfl

theorem append_inj_snoc {α : Type*} {t s : List α} {a b : α} (h : t ++ [b] = s ++ [a]) :
    t = s ∧ b = a := by
  have hlen : t.length = s.length := by
    have := congrArg List.length h
    simp at this
    omega
  have h2 := List.append_inj h hlen
  exact ⟨h2.1, by simpa using h2.2⟩

theorem ofStrat_next_some_of_notP (σ : Strategy A) (t : List A.M) (a : A.M)
    (ha : A.lab a ≠ Pl.P) : (ofStrategy σ).next t (some a) = 0 := by
  by_contra hne
  exact ha ((ofStrategy σ).legal t a hne).2.1

theorem ofStrat_next_some_eq_one (σ : Strategy A) {t : List A.M} {a : A.M}
    (hmem : t ++ [a] ∈ σ.carrier) (hP : A.lab a = Pl.P) :
    (ofStrategy σ).next t (some a) = 1 := by
  classical
  have hex : ∃ b, t ++ [b] ∈ σ.carrier ∧ A.lab b = Pl.P := ⟨a, hmem, hP⟩
  have hchoose : hex.choose = a := by
    obtain ⟨h1, h2⟩ := hex.choose_spec
    exact σ.deterministic t hex.choose a h1 hmem h2 hP
  show (if h : ∃ b, t ++ [b] ∈ σ.carrier ∧ A.lab b = Pl.P then PMF.pure (some h.choose)
    else PMF.pure none) (some a) = 1
  rw [dif_pos hex, PMF.pure_apply]
  simp [hchoose]

theorem ofStrat_next_some_eq_zero (σ : Strategy A) {t : List A.M} {a : A.M}
    (hmem : t ++ [a] ∉ σ.carrier) (_hP : A.lab a = Pl.P) :
    (ofStrategy σ).next t (some a) = 0 := by
  classical
  show (if h : ∃ b, t ++ [b] ∈ σ.carrier ∧ A.lab b = Pl.P then PMF.pure (some h.choose)
    else PMF.pure none) (some a) = 0
  by_cases hex : ∃ b, t ++ [b] ∈ σ.carrier ∧ A.lab b = Pl.P
  · rw [dif_pos hex, PMF.pure_apply]
    apply if_neg
    intro hsome
    have hchoose : hex.choose = a := by simpa using hsome.symm
    exact hmem (hchoose ▸ hex.choose_spec.1)
  · rw [dif_neg hex, PMF.pure_apply]
    simp

open Classical in
noncomputable def consInd (σ : Strategy A) (t : List A.M) : ℝ≥0∞ :=
  if t ∈ σ.carrier then 1 else 0

noncomputable def zmass (μ : PMF (Strategy A)) (t : List A.M) : ℝ≥0∞ :=
  ∑' σ, μ σ * consInd σ t

theorem consInd_snoc_O (σ : Strategy A) {s : List A.M} {r : A.M}
    (hrO : A.lab r = Pl.O) (hrpos : s ++ [r] ∈ A.pos) :
    consInd σ (s ++ [r]) = consInd σ s := by
  have hiff : s ++ [r] ∈ σ.carrier ↔ s ∈ σ.carrier := by
    constructor
    · intro h
      exact σ.prefix_closed s (s ++ [r]) ⟨[r], by simp⟩ h
    · intro h
      exact σ.receptive s r h hrO hrpos
  by_cases hs : s ∈ σ.carrier
  · rw [consInd, if_pos (hiff.2 hs), consInd, if_pos hs]
  · rw [consInd, if_neg (fun h => hs (hiff.1 h)), consInd, if_neg hs]

theorem consInd_snoc_P (σ : Strategy A) {t : List A.M} {a : A.M}
    (haP : A.lab a = Pl.P) :
    consInd σ (t ++ [a]) = consInd σ t * (ofStrategy σ).next t (some a) := by
  by_cases ht : t ∈ σ.carrier
  · by_cases hta : t ++ [a] ∈ σ.carrier
    · rw [consInd, if_pos hta, consInd, if_pos ht,
        ofStrat_next_some_eq_one σ hta haP]
      simp
    · rw [consInd, if_neg hta, consInd, if_pos ht,
        ofStrat_next_some_eq_zero σ hta haP]
      simp
  · have hta : t ++ [a] ∉ σ.carrier := fun h =>
      ht (σ.prefix_closed t (t ++ [a]) ⟨[a], by simp⟩ h)
    rw [consInd, if_neg hta, consInd, if_neg ht]
    simp

theorem zmass_snoc_O (μ : PMF (Strategy A)) {s : List A.M} {r : A.M}
    (hrO : A.lab r = Pl.O) (hrpos : s ++ [r] ∈ A.pos) :
    zmass μ (s ++ [r]) = zmass μ s :=
  tsum_congr fun σ => by rw [consInd_snoc_O σ hrO hrpos]

theorem zmass_nil (μ : PMF (Strategy A)) : zmass μ [] = 1 := by
  have h1 : ∀ σ : Strategy A, consInd σ [] = 1 := fun σ => if_pos σ.nil_mem
  unfold zmass
  simp [h1, PMF.tsum_coe]

theorem consInd_le_one (σ : Strategy A) (t : List A.M) : consInd σ t ≤ 1 := by
  unfold consInd
  split_ifs <;> simp

theorem zmass_le_one (μ : PMF (Strategy A)) (t : List A.M) : zmass μ t ≤ 1 := by
  unfold zmass
  calc ∑' σ, μ σ * consInd σ t ≤ ∑' σ, μ σ := by
        apply ENNReal.tsum_le_tsum
        intro σ
        calc μ σ * consInd σ t ≤ μ σ * 1 :=
              mul_le_mul le_rfl (consInd_le_one σ t) zero_le zero_le
          _ = μ σ := mul_one _
    _ = 1 := PMF.tsum_coe μ

noncomputable def condPMF (μ : PMF (Strategy A)) (t : List A.M)
    (hZ : zmass μ t ≠ 0) : PMF (Strategy A) :=
  ⟨fun σ => (μ σ * consInd σ t) / zmass μ t, by
    have htop : zmass μ t ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (zmass_le_one μ t)
    have h1 : (∑' σ, (μ σ * consInd σ t) / zmass μ t) = 1 := by
      simp only [ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
      exact ENNReal.inv_mul_cancel hZ htop
    have hs := (ENNReal.summable (f := fun σ => (μ σ * consInd σ t) / zmass μ t)).hasSum
    rwa [h1] at hs⟩

noncomputable def behOfMixed (μ : PMF (Strategy A)) : BehStrategy A where
  next t := if hZ : zmass μ t ≠ 0 then
      (condPMF μ t hZ).bind (fun σ => (ofStrategy σ).next t)
    else PMF.pure none
  legal := by
    intro t a ha
    by_cases hZ : zmass μ t ≠ 0
    · rw [dif_pos hZ, PMF.bind_apply] at ha
      obtain ⟨σ, hσ⟩ : ∃ σ, condPMF μ t hZ σ * (ofStrategy σ).next t (some a) ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        exact ha (by simp [h])
      have hnext : (ofStrategy σ).next t (some a) ≠ 0 :=
        fun h0 => hσ (by rw [h0]; simp)
      exact (ofStrategy σ).legal t a hnext
    · rw [dif_neg hZ, PMF.pure_apply] at ha
      exact absurd (if_neg (by simp)) ha

theorem behOfMixed_next_of_ne (μ : PMF (Strategy A)) {t : List A.M}
    (hZ : zmass μ t ≠ 0) (o : Option A.M) :
    (behOfMixed μ).next t o =
      ∑' σ, ((μ σ * consInd σ t) / zmass μ t) * (ofStrategy σ).next t o := by
  show (if hZ' : zmass μ t ≠ 0 then
      (condPMF μ t hZ').bind (fun σ => (ofStrategy σ).next t)
    else PMF.pure none) o = _
  rw [dif_pos hZ, PMF.bind_apply]
  refine tsum_congr fun σ => ?_
  rfl

theorem zmass_mul_beh_next (μ : PMF (Strategy A)) {t : List A.M}
    (hZ : zmass μ t ≠ 0) (o : Option A.M) :
    zmass μ t * (behOfMixed μ).next t o =
      ∑' σ, μ σ * consInd σ t * (ofStrategy σ).next t o := by
  have htop : zmass μ t ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (zmass_le_one μ t)
  rw [behOfMixed_next_of_ne μ hZ o, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun σ => ?_
  rw [← mul_assoc, ENNReal.mul_div_cancel hZ htop]

theorem playOut_behOfMixed (μ : PMF (Strategy A)) :
    ∀ (rs s : List A.M) (p : List A.M),
      zmass μ s * playOut (behOfMixed μ) s rs p =
        ∑' σ, (μ σ * consInd σ s) * playOut (ofStrategy σ) s rs p := by
  intro rs
  induction rs with
  | nil =>
    intro s p
    have e1 : playOut (behOfMixed μ) s [] p = PMF.pure s p := by rw [playOut_nil]
    have e2 : ∀ σ : Strategy A, playOut (ofStrategy σ) s [] p = PMF.pure s p :=
      fun σ => by rw [playOut_nil]
    rw [e1]
    simp_rw [e2]
    unfold zmass
    rw [← ENNReal.tsum_mul_right]
  | cons r rs ih =>
    intro s p
    by_cases hlegal : A.lab r = Pl.O ∧ s ++ [r] ∈ A.pos
    · obtain ⟨hrO, hrpos⟩ := hlegal
      by_cases hZs : zmass μ s = 0
      · rw [hZs, zero_mul]
        have hterm : ∀ σ : Strategy A, μ σ * consInd σ s = 0 := by
          intro σ
          have hle : μ σ * consInd σ s ≤ zmass μ s := ENNReal.le_tsum σ
          rw [hZs] at hle
          exact le_antisymm hle zero_le
        simp [hterm]
      · have hZt : zmass μ (s ++ [r]) ≠ 0 := by
          rw [zmass_snoc_O μ hrO hrpos]; exact hZs
        have key : ∀ o : Option A.M,
            zmass μ s * ((behOfMixed μ).next (s ++ [r]) o *
              ((o.elim (PMF.pure (s ++ [r]))
                (fun a => playOut (behOfMixed μ) (s ++ [r] ++ [a]) rs)) p)) =
            ∑' σ, (μ σ * consInd σ s) * ((ofStrategy σ).next (s ++ [r]) o *
              ((o.elim (PMF.pure (s ++ [r]))
                (fun a => playOut (ofStrategy σ) (s ++ [r] ++ [a]) rs)) p)) := by
          intro o
          cases o with
          | none =>
            show zmass μ s * ((behOfMixed μ).next (s ++ [r]) none * PMF.pure (s ++ [r]) p) =
              ∑' σ, (μ σ * consInd σ s) * ((ofStrategy σ).next (s ++ [r]) none *
                PMF.pure (s ++ [r]) p)
            have h1 : zmass μ s * ((behOfMixed μ).next (s ++ [r]) none *
                  PMF.pure (s ++ [r]) p)
                = (∑' σ, μ σ * consInd σ (s ++ [r]) *
                    (ofStrategy σ).next (s ++ [r]) none) * PMF.pure (s ++ [r]) p := by
              rw [← zmass_mul_beh_next μ hZt none, zmass_snoc_O μ hrO hrpos]
              ring
            rw [h1, ← ENNReal.tsum_mul_right]
            refine tsum_congr fun σ => ?_
            rw [consInd_snoc_O σ hrO hrpos]
            ring
          | some a =>
            show zmass μ s * ((behOfMixed μ).next (s ++ [r]) (some a) *
                playOut (behOfMixed μ) (s ++ [r] ++ [a]) rs p) =
              ∑' σ, (μ σ * consInd σ s) * ((ofStrategy σ).next (s ++ [r]) (some a) *
                playOut (ofStrategy σ) (s ++ [r] ++ [a]) rs p)
            by_cases haP : A.lab a = Pl.P
            · have hR : (∑' σ, (μ σ * consInd σ s) *
                    ((ofStrategy σ).next (s ++ [r]) (some a) *
                      playOut (ofStrategy σ) (s ++ [r] ++ [a]) rs p))
                  = zmass μ (s ++ [r] ++ [a]) *
                      playOut (behOfMixed μ) (s ++ [r] ++ [a]) rs p := by
                rw [ih (s ++ [r] ++ [a]) p]
                refine tsum_congr fun σ => ?_
                rw [consInd_snoc_P σ haP, consInd_snoc_O σ hrO hrpos]
                ring
              have hZ' : zmass μ (s ++ [r] ++ [a]) =
                  zmass μ s * (behOfMixed μ).next (s ++ [r]) (some a) := by
                have e1 : zmass μ (s ++ [r] ++ [a]) =
                    ∑' σ, μ σ * consInd σ (s ++ [r]) *
                      (ofStrategy σ).next (s ++ [r]) (some a) := by
                  unfold zmass
                  refine tsum_congr fun σ => ?_
                  rw [consInd_snoc_P σ haP]
                  ring
                rw [e1, ← zmass_mul_beh_next μ hZt (some a), zmass_snoc_O μ hrO hrpos]
              rw [hR, hZ']
              ring
            · have key0 : ∀ σ : Strategy A, (ofStrategy σ).next (s ++ [r]) (some a) = 0 :=
                fun σ => ofStrat_next_some_of_notP σ _ _ haP
              have hβ0 : (behOfMixed μ).next (s ++ [r]) (some a) = 0 := by
                rw [behOfMixed_next_of_ne μ hZt]
                simp [key0]
              simp [hβ0, key0]
        have hRHS : (∑' σ, (μ σ * consInd σ s) * playOut (ofStrategy σ) s (r :: rs) p)
            = ∑' o, ∑' σ, (μ σ * consInd σ s) * ((ofStrategy σ).next (s ++ [r]) o *
                ((o.elim (PMF.pure (s ++ [r]))
                  (fun a => playOut (ofStrategy σ) (s ++ [r] ++ [a]) rs)) p)) := by
          calc (∑' σ, (μ σ * consInd σ s) * playOut (ofStrategy σ) s (r :: rs) p)
              = ∑' σ, ∑' o, (μ σ * consInd σ s) * ((ofStrategy σ).next (s ++ [r]) o *
                  ((o.elim (PMF.pure (s ++ [r]))
                    (fun a => playOut (ofStrategy σ) (s ++ [r] ++ [a]) rs)) p)) := by
                refine tsum_congr fun σ => ?_
                rw [playOut_cons (ofStrategy σ) s r rs, if_pos ⟨hrO, hrpos⟩, PMF.bind_apply,
                  ← ENNReal.tsum_mul_left]
            _ = ∑' o, ∑' σ, (μ σ * consInd σ s) * ((ofStrategy σ).next (s ++ [r]) o *
                  ((o.elim (PMF.pure (s ++ [r]))
                    (fun a => playOut (ofStrategy σ) (s ++ [r] ++ [a]) rs)) p)) :=
                ENNReal.tsum_comm
        rw [playOut_cons (behOfMixed μ) s r rs, if_pos ⟨hrO, hrpos⟩, PMF.bind_apply,
          ← ENNReal.tsum_mul_left, hRHS]
        exact tsum_congr key
    · have e1 : playOut (behOfMixed μ) s (r :: rs) p = PMF.pure s p := by
        rw [playOut_cons (behOfMixed μ) s r rs, if_neg hlegal]
      have e2 : ∀ σ : Strategy A, playOut (ofStrategy σ) s (r :: rs) p = PMF.pure s p :=
        fun σ => by rw [playOut_cons (ofStrategy σ) s r rs, if_neg hlegal]
      rw [e1]
      simp_rw [e2]
      unfold zmass
      rw [← ENNReal.tsum_mul_right]

theorem kuhn_mixed_to_beh (μ : PMF (Strategy A)) :
    ∃ β : BehStrategy A, ∀ rs p : List A.M,
      playOut β [] rs p = ∑' σ, μ σ * playOut (ofStrategy σ) [] rs p := by
  refine ⟨behOfMixed μ, fun rs p => ?_⟩
  have h := playOut_behOfMixed μ rs [] p
  rw [zmass_nil, one_mul] at h
  rw [h]
  refine tsum_congr fun σ => ?_
  have h1 : consInd σ [] = 1 := if_pos σ.nil_mem
  rw [h1, mul_one]

def encOf (N : ℕ) (t : List A.M) : Fin N → Option A.M :=
  fun i => t[i.val]?

def decodeOf (N : ℕ) (g : Fin N → Option A.M) : List A.M :=
  (List.range N).filterMap (fun i => if h : i < N then g ⟨i, h⟩ else none)

theorem filterMap_range_getElem (s : List A.M) (N : ℕ) :
    (List.range N).filterMap (fun i => s[i]?) = s.take N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.take_add_one]
    cases h : s[n]? <;> simp [h]

theorem decode_enc (N : ℕ) {t : List A.M} (h : t.length ≤ N) :
    decodeOf N (encOf N t) = t := by
  unfold decodeOf encOf
  have hcong : (List.range N).filterMap (fun i => if h : i < N then t[i]? else none)
      = (List.range N).filterMap (fun i => t[i]?) := by
    refine List.filterMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    rw [dif_pos hi]
  rw [hcong, filterMap_range_getElem]
  exact List.take_of_length_le h

def fOfFun (N : ℕ) (F : (Fin N → Option A.M) → Option A.M) (t : List A.M) : Option A.M :=
  if h : t.length ≤ N then F (encOf N t) else none

theorem fOfFun_of_le (N : ℕ) (F : (Fin N → Option A.M) → Option A.M)
    {t : List A.M} (h : t.length ≤ N) : fOfFun N F t = F (encOf N t) :=
  dif_pos h

def carrierOfFun (N : ℕ) (F : (Fin N → Option A.M) → Option A.M) : Set (List A.M) :=
  {s | s ∈ A.pos ∧ ∀ t a, t ++ [a] <+: s → A.lab a = Pl.P →
    PlayerToMove A t ∧ fOfFun N F t = some a}

noncomputable def stratOfFun (N : ℕ) (F : (Fin N → Option A.M) → Option A.M) :
    Strategy A where
  carrier := carrierOfFun N F
  nil_mem := by
    refine ⟨A.nil_mem, fun t a h => ?_⟩
    have hle := h.length_le
    simp at hle
  subset_pos := fun _ h => h.1
  prefix_closed := by
    intro s t hst ht
    exact ⟨A.prefix_closed s t hst ht.1, fun u a hua ha => ht.2 u a (hua.trans hst) ha⟩
  first_O := by
    intro a s h
    cases hlab : A.lab a with
    | O => rfl
    | P =>
      exfalso
      obtain ⟨⟨m, hm, -⟩, -⟩ := h.2 [] a ⟨s, by simp⟩ hlab
      simp at hm
  deterministic := by
    intro s a b ha hb haP hbP
    have e1 := (ha.2 s a ⟨[], by simp⟩ haP).2
    have e2 := (hb.2 s b ⟨[], by simp⟩ hbP).2
    have : some a = some b := e1.symm.trans e2
    simpa using this
  receptive := by
    intro s a hs haO hpos
    refine ⟨hpos, fun t b htb hbP => ?_⟩
    rcases prefix_snoc_cases htb with h | h
    · exact hs.2 t b h hbP
    · obtain ⟨rfl, rfl⟩ := append_inj_snoc h
      rw [haO] at hbP
      cases hbP

theorem mem_stratOfFun (N : ℕ) (F : (Fin N → Option A.M) → Option A.M) (s : List A.M) :
    s ∈ (stratOfFun N F).carrier ↔
      s ∈ A.pos ∧ ∀ t a, t ++ [a] <+: s → A.lab a = Pl.P →
        PlayerToMove A t ∧ fOfFun N F t = some a :=
  Iff.rfl

theorem ofStrat_stratOfFun_none (N : ℕ) (F : (Fin N → Option A.M) → Option A.M)
    {t : List A.M} (_hmem : t ∈ (stratOfFun N F).carrier)
    (hF : fOfFun N F t = none) :
    (ofStrategy (stratOfFun N F)).next t = PMF.pure none := by
  classical
  show (if h : ∃ b, t ++ [b] ∈ (stratOfFun N F).carrier ∧ A.lab b = Pl.P then
      PMF.pure (some h.choose) else PMF.pure none) = PMF.pure none
  rw [dif_neg]
  rintro ⟨b, hb, hbP⟩
  have e := (hb.2 t b ⟨[], by simp⟩ hbP).2
  rw [hF] at e
  cases e

theorem ofStrat_stratOfFun_some (N : ℕ) (F : (Fin N → Option A.M) → Option A.M)
    {t : List A.M} {a : A.M} (hmem : t ∈ (stratOfFun N F).carrier)
    (hF : fOfFun N F t = some a) (haP : A.lab a = Pl.P)
    (hptm : PlayerToMove A t) (hpos : t ++ [a] ∈ A.pos) :
    (ofStrategy (stratOfFun N F)).next t = PMF.pure (some a) := by
  classical
  have hmem' : t ++ [a] ∈ (stratOfFun N F).carrier := by
    refine ⟨hpos, fun u b hub hbP => ?_⟩
    rcases prefix_snoc_cases hub with h | h
    · exact hmem.2 u b h hbP
    · obtain ⟨rfl, rfl⟩ := append_inj_snoc h
      exact ⟨hptm, hF⟩
  have hex : ∃ b, t ++ [b] ∈ (stratOfFun N F).carrier ∧ A.lab b = Pl.P :=
    ⟨a, hmem', haP⟩
  have hchoose : hex.choose = a :=
    (stratOfFun N F).deterministic t hex.choose a hex.choose_spec.1 hmem'
      hex.choose_spec.2 haP
  show (if h : ∃ b, t ++ [b] ∈ (stratOfFun N F).carrier ∧ A.lab b = Pl.P then
      PMF.pure (some h.choose) else PMF.pure none) = PMF.pure (some a)
  rw [dif_pos hex, hchoose]

open Classical in
noncomputable def decHist (s : List A.M) : Finset (List A.M) :=
  (s.inits.toFinset).filter (fun t => ∃ a, t ++ [a] <+: s ∧ A.lab a = Pl.P)

theorem mem_decHist {s t : List A.M} :
    t ∈ decHist s ↔ t <+: s ∧ ∃ a, t ++ [a] <+: s ∧ A.lab a = Pl.P := by
  simp [decHist, List.mem_inits]

theorem getElem_prefix_snoc {t s : List A.M} {a : A.M} (h : t ++ [a] <+: s) :
    s[t.length]? = some a := by
  obtain ⟨w, hw⟩ := h
  rw [← hw,
    List.getElem?_append_left (l₁ := t ++ [a]) (l₂ := w) (i := t.length) (by simp),
    List.getElem?_append_right (l₁ := t) (l₂ := [a]) (i := t.length) (by simp)]
  simp

theorem ptm_of_prefix_snoc {s t : List A.M} (hs : s ∈ A.pos) {a : A.M}
    (ht : t ++ [a] <+: s) (haP : A.lab a = Pl.P) (htne : t ≠ []) :
    PlayerToMove A t := by
  cases hm : t.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hm) htne
  | some m =>
    refine ⟨m, hm, ?_⟩
    obtain ⟨w, hw⟩ := ht
    have hs_eq : s = t ++ a :: w := by
      rw [← hw]
      simp [List.append_assoc]
    have halt := A.alt s hs
    rw [hs_eq] at halt
    have hne : A.lab m ≠ A.lab a :=
      (List.isChain_append.1 halt).2.2 m hm a (by simp)
    cases hlab : A.lab m with
    | O => rfl
    | P => exact absurd (hlab.trans haP.symm) hne

theorem prefix_snoc_self (t : List A.M) (b : A.M) : t <+: t ++ [b] := ⟨[b], by simp⟩

theorem prod_decHist (β : BehStrategy A) (s : List A.M) :
    ∏ t ∈ decHist s, β.next t (s[t.length]?) = playProb β s := by
  classical
  induction s using List.reverseRecOn with
  | nil =>
    have hnil : decHist ([] : List A.M) = ∅ := by
      ext t
      simp only [mem_decHist, Finset.notMem_empty, iff_false]
      rintro ⟨-, a, ha, -⟩
      have hle := ha.length_le
      simp at hle
    rw [hnil, playProb_nil]
    simp
  | append_singleton s a ih =>
    have hfac : ∀ t ∈ decHist s, (s ++ [a])[t.length]? = s[t.length]? := by
      intro t ht
      obtain ⟨-, b, hb, -⟩ := mem_decHist.mp ht
      have hlt : t.length < s.length := by
        have hle := hb.length_le
        simp at hle
        omega
      rw [List.getElem?_append_left hlt]
    have hprod : ∏ t ∈ decHist s, β.next t ((s ++ [a])[t.length]?) =
        ∏ t ∈ decHist s, β.next t (s[t.length]?) :=
      Finset.prod_congr rfl fun t ht => by rw [hfac t ht]
    have hD : decHist (s ++ [a]) =
        if A.lab a = Pl.P then insert s (decHist s) else decHist s := by
      by_cases haP : A.lab a = Pl.P
      · rw [if_pos haP]
        ext t
        simp only [mem_decHist, Finset.mem_insert]
        constructor
        · rintro ⟨ht, b, hb, hbP⟩
          rcases prefix_snoc_cases hb with h | h
          · exact Or.inr ⟨(prefix_snoc_self t b).trans h, b, h, hbP⟩
          · obtain ⟨rfl, rfl⟩ := append_inj_snoc h
            exact Or.inl rfl
        · rintro (rfl | ⟨ht, b, hb, hbP⟩)
          · exact ⟨prefix_snoc_self t a, a, ⟨[], by simp⟩, haP⟩
          · exact ⟨ht.trans ⟨[a], by simp⟩, b, hb.trans ⟨[a], by simp⟩, hbP⟩
      · rw [if_neg haP]
        ext t
        simp only [mem_decHist]
        constructor
        · rintro ⟨ht, b, hb, hbP⟩
          rcases prefix_snoc_cases hb with h | h
          · exact ⟨(prefix_snoc_self t b).trans h, b, h, hbP⟩
          · obtain ⟨rfl, rfl⟩ := append_inj_snoc h
            exact absurd hbP haP
        · rintro ⟨ht, b, hb, hbP⟩
          exact ⟨ht.trans ⟨[a], by simp⟩, b, hb.trans ⟨[a], by simp⟩, hbP⟩
    by_cases haP : A.lab a = Pl.P
    · have hsnot : s ∉ decHist s := by
        intro hs
        obtain ⟨-, b, hb, -⟩ := mem_decHist.mp hs
        have hle := hb.length_le
        simp at hle
      have hslen : (s ++ [a])[s.length]? = some a := by simp
      rw [hD, if_pos haP, playProb_snoc, if_pos haP, ← ih,
        Finset.prod_insert hsnot, hslen, hprod]
      ring
    · rw [hD, if_neg haP, playProb_snoc, if_neg haP, ← ih, hprod]
      simp

open Classical in
theorem carrier_iff_J (N : ℕ) (F : (Fin N → Option A.M) → Option A.M)
    {s : List A.M} (hs : s ∈ A.pos) (hsN : s.length ≤ N)
    (hptm : ∀ t a, t ++ [a] <+: s → A.lab a = Pl.P → PlayerToMove A t) :
    s ∈ (stratOfFun N F).carrier ↔
      ∀ g ∈ (decHist s).image (encOf N), F g = s[(decodeOf N g).length]? := by
  constructor
  · intro hmem g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨htpre, a, ha, haP⟩ := mem_decHist.mp ht
    have htN : t.length ≤ N := le_trans htpre.length_le hsN
    have e1 : fOfFun N F t = some a := (hmem.2 t a ha haP).2
    rw [fOfFun_of_le N F htN] at e1
    rw [decode_enc N htN, getElem_prefix_snoc ha]
    exact e1
  · intro hJ
    refine ⟨hs, fun t a ht haP => ⟨hptm t a ht haP, ?_⟩⟩
    have htN : t.length ≤ N := by
      have hle := ht.length_le
      simp only [List.length_append, List.length_singleton] at hle
      omega
    rw [fOfFun_of_le N F htN]
    have htdec : t ∈ decHist s :=
      mem_decHist.mpr ⟨(prefix_snoc_self t a).trans ht, a, ht, haP⟩
    have hmem : encOf N t ∈ (decHist s).image (encOf N) :=
      Finset.mem_image.mpr ⟨t, htdec, rfl⟩
    have h2 := hJ (encOf N t) hmem
    rw [decode_enc N htN, getElem_prefix_snoc ht] at h2
    exact h2

noncomputable def prodPMF [Fintype A.M] (N : ℕ) (β : BehStrategy A) :
    PMF ((Fin N → Option A.M) → Option A.M) :=
  ⟨fun F => ∏ g, β.next (decodeOf N g) (F g), by
    classical
    have h1 : (∑' F : (Fin N → Option A.M) → Option A.M,
        ∏ g : Fin N → Option A.M, β.next (decodeOf N g) (F g)) = 1 := by
      calc (∑' F : (Fin N → Option A.M) → Option A.M,
              ∏ g : Fin N → Option A.M, β.next (decodeOf N g) (F g))
          = ∑ F : (Fin N → Option A.M) → Option A.M,
              ∏ g : Fin N → Option A.M, β.next (decodeOf N g) (F g) := tsum_fintype _
        _ = ∑ F ∈ Fintype.piFinset (fun _ => Finset.univ),
              ∏ g, β.next (decodeOf N g) (F g) := by
            rw [Fintype.piFinset_univ]
        _ = ∏ g, ∑ x ∈ Finset.univ, β.next (decodeOf N g) x :=
            (Finset.prod_univ_sum _ _).symm
        _ = ∏ _g : Fin N → Option A.M, (1 : ℝ≥0∞) :=
            Finset.prod_congr rfl fun g _ =>
              (tsum_fintype (β.next (decodeOf N g))).symm.trans (PMF.tsum_coe _)
        _ = 1 := Finset.prod_const_one
    have hs := (ENNReal.summable
      (f := fun F : (Fin N → Option A.M) → Option A.M =>
        ∏ g, β.next (decodeOf N g) (F g))).hasSum
    rwa [h1] at hs⟩

theorem prodPMF_apply [Fintype A.M] (N : ℕ) (β : BehStrategy A)
    (F : (Fin N → Option A.M) → Option A.M) :
    prodPMF N β F = ∏ g, β.next (decodeOf N g) (F g) := rfl

open Classical in
theorem prodPMF_tsum_ite [Fintype A.M] (N : ℕ) (β : BehStrategy A)
    (J : Finset (Fin N → Option A.M)) (c : (Fin N → Option A.M) → Option A.M) :
    (∑' F, prodPMF N β F * (if ∀ g ∈ J, F g = c g then 1 else 0)) =
      ∏ g ∈ J, β.next (decodeOf N g) (c g) := by
  classical
  rw [tsum_fintype]
  have hfilter : (Finset.univ.filter (fun F => ∀ g ∈ J, F g = c g)) =
      Fintype.piFinset (fun g => if g ∈ J then {c g} else Finset.univ) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h g
      by_cases hg : g ∈ J
      · simp [hg, h g hg]
      · simp [hg]
    · intro h g hg
      have hg2 := h g
      simp [hg] at hg2
      exact hg2
  calc ∑ F, prodPMF N β F * (if ∀ g ∈ J, F g = c g then 1 else 0)
      = ∑ F ∈ Finset.univ.filter (fun F => ∀ g ∈ J, F g = c g), prodPMF N β F := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun F _ => ?_
        by_cases h : ∀ g ∈ J, F g = c g <;> simp [h]
    _ = ∑ F ∈ Fintype.piFinset (fun g => if g ∈ J then {c g} else Finset.univ),
          ∏ g, β.next (decodeOf N g) (F g) := by
        rw [hfilter]
        refine Finset.sum_congr rfl fun F _ => ?_
        exact prodPMF_apply N β F
    _ = ∏ g, ∑ x ∈ (if g ∈ J then {c g} else Finset.univ),
          β.next (decodeOf N g) x := (Finset.prod_univ_sum _ _).symm
    _ = ∏ g ∈ J, β.next (decodeOf N g) (c g) := by
        have hfac : ∀ g : Fin N → Option A.M,
            (∑ x ∈ (if g ∈ J then {c g} else Finset.univ), β.next (decodeOf N g) x) =
              if g ∈ J then β.next (decodeOf N g) (c g) else 1 := by
          intro g
          by_cases hg : g ∈ J
          · simp [hg]
          · rw [if_neg hg, if_neg hg]
            exact (tsum_fintype _).symm.trans (PMF.tsum_coe _)
        calc ∏ g, ∑ x ∈ (if g ∈ J then {c g} else Finset.univ),
              β.next (decodeOf N g) x
            = ∏ g, (if g ∈ J then β.next (decodeOf N g) (c g) else 1) :=
              Finset.prod_congr rfl fun g _ => hfac g
          _ = ∏ g ∈ J, β.next (decodeOf N g) (c g) := by
              rw [← Finset.prod_subset (Finset.subset_univ J)
                (f := fun g => if g ∈ J then β.next (decodeOf N g) (c g) else 1)
                (fun g _ hg => if_neg hg)]
              exact Finset.prod_congr rfl fun g hg => if_pos hg

theorem playProb_eq_zero_of_first (β : BehStrategy A) {s : List A.M}
    (hfirst : ∃ a, [a] <+: s ∧ A.lab a = Pl.P) : playProb β s = 0 := by
  obtain ⟨a, ha, haP⟩ := hfirst
  have hmem : [] ∈ decHist s :=
    mem_decHist.mpr ⟨⟨s, by simp⟩, a, ha, haP⟩
  have hfac : β.next [] (s[0]?) = 0 := by
    have hget : s[0]? = some a :=
      getElem_prefix_snoc (t := ([] : List A.M)) (by simpa using ha)
    rw [hget]
    by_contra hne
    obtain ⟨m, hm, -⟩ := (β.legal [] a hne).1
    simp at hm
  rw [← prod_decHist β s]
  exact Finset.prod_eq_zero hmem hfac

open Classical in
theorem sum_cons_eq_playProb [Fintype A.M] (β : BehStrategy A) (N : ℕ)
    (hN : ∀ s ∈ A.pos, s.length ≤ N) {s : List A.M} (hs : s ∈ A.pos) :
    (∑' F, prodPMF N β F * (if s ∈ (stratOfFun N F).carrier then 1 else 0)) =
      playProb β s := by
  classical
  have hsN := hN s hs
  by_cases hfirst : ∃ a, [a] <+: s ∧ A.lab a = Pl.P
  · have hnot : ∀ F, s ∉ (stratOfFun N F).carrier := by
      intro F hmem
      obtain ⟨a, ha, haP⟩ := hfirst
      obtain ⟨⟨m, hm, -⟩, -⟩ := hmem.2 [] a (by simpa using ha) haP
      simp at hm
    rw [playProb_eq_zero_of_first β hfirst]
    simp [hnot]
  · have hptm : ∀ t a, t ++ [a] <+: s → A.lab a = Pl.P → PlayerToMove A t := by
      intro t a ht haP
      by_cases ht0 : t = []
      · subst ht0
        exact absurd ⟨a, by simpa using ht, haP⟩ hfirst
      · exact ptm_of_prefix_snoc hs ht haP ht0
    have hiff : ∀ F, (s ∈ (stratOfFun N F).carrier ↔
        ∀ g ∈ (decHist s).image (encOf N), F g = s[(decodeOf N g).length]?) :=
      fun F => carrier_iff_J N F hs hsN hptm
    have hinj : ∀ x ∈ decHist s, ∀ y ∈ decHist s, encOf N x = encOf N y → x = y := by
      intro x hx y hy hxy
      have hxN : x.length ≤ N := le_trans (mem_decHist.mp hx).1.length_le hsN
      have hyN : y.length ≤ N := le_trans (mem_decHist.mp hy).1.length_le hsN
      have h2 := congrArg (decodeOf N) hxy
      rwa [decode_enc N hxN, decode_enc N hyN] at h2
    calc (∑' F, prodPMF N β F * (if s ∈ (stratOfFun N F).carrier then 1 else 0))
        = ∑' F, prodPMF N β F *
            (if ∀ g ∈ (decHist s).image (encOf N), F g = s[(decodeOf N g).length]?
             then 1 else 0) := by
          refine tsum_congr fun F => ?_
          by_cases hc : s ∈ (stratOfFun N F).carrier
          · rw [if_pos hc, if_pos ((hiff F).mp hc)]
          · rw [if_neg hc, if_neg (fun h => hc ((hiff F).mpr h))]
      _ = ∏ g ∈ (decHist s).image (encOf N),
            β.next (decodeOf N g) (s[(decodeOf N g).length]?) :=
          prodPMF_tsum_ite N β _ _
      _ = ∏ t ∈ decHist s, β.next t (s[t.length]?) := by
          rw [Finset.prod_image hinj]
          refine Finset.prod_congr rfl fun t ht => ?_
          have htN : t.length ≤ N := le_trans (mem_decHist.mp ht).1.length_le hsN
          rw [decode_enc N htN]
      _ = playProb β s := prod_decHist β s

open Classical in
theorem sum_cons_enc_eq [Fintype A.M] (β : BehStrategy A) (N : ℕ)
    (hN : ∀ s ∈ A.pos, s.length ≤ N) {s : List A.M} (hs : s ∈ A.pos)
    (i0 : Fin N → Option A.M) (o : Option A.M)
    (hi0 : i0 ∉ (decHist s).image (encOf N)) :
    (∑' F, prodPMF N β F * ((if s ∈ (stratOfFun N F).carrier then 1 else 0) *
      (if F i0 = o then 1 else 0))) =
      playProb β s * β.next (decodeOf N i0) o := by
  classical
  have hsN := hN s hs
  have hupd_ne : ∀ (c : (Fin N → Option A.M) → Option A.M) (o : Option A.M)
      {g : Fin N → Option A.M}, g ≠ i0 → Function.update c i0 o g = c g := by
    intro c o g hg
    unfold Function.update
    rw [dif_neg hg]
  have hupd_self : ∀ (c : (Fin N → Option A.M) → Option A.M) (o : Option A.M),
      Function.update c i0 o i0 = o := by
    intro c o
    unfold Function.update
    rw [dif_pos rfl]
  by_cases hfirst : ∃ a, [a] <+: s ∧ A.lab a = Pl.P
  · have hnot : ∀ F, s ∉ (stratOfFun N F).carrier := by
      intro F hmem
      obtain ⟨a, ha, haP⟩ := hfirst
      obtain ⟨⟨m, hm, -⟩, -⟩ := hmem.2 [] a (by simpa using ha) haP
      simp at hm
    rw [playProb_eq_zero_of_first β hfirst, zero_mul]
    simp [hnot]
  · have hptm : ∀ t a, t ++ [a] <+: s → A.lab a = Pl.P → PlayerToMove A t := by
      intro t a ht haP
      by_cases ht0 : t = []
      · subst ht0
        exact absurd ⟨a, by simpa using ht, haP⟩ hfirst
      · exact ptm_of_prefix_snoc hs ht haP ht0
    have hiff : ∀ F, (s ∈ (stratOfFun N F).carrier ↔
        ∀ g ∈ (decHist s).image (encOf N), F g = s[(decodeOf N g).length]?) :=
      fun F => carrier_iff_J N F hs hsN hptm
    have hinj : ∀ x ∈ decHist s, ∀ y ∈ decHist s, encOf N x = encOf N y → x = y := by
      intro x hx y hy hxy
      have hxN : x.length ≤ N := le_trans (mem_decHist.mp hx).1.length_le hsN
      have hyN : y.length ≤ N := le_trans (mem_decHist.mp hy).1.length_le hsN
      have h2 := congrArg (decodeOf N) hxy
      rwa [decode_enc N hxN, decode_enc N hyN] at h2
    have hpp : (∏ g ∈ (decHist s).image (encOf N),
          β.next (decodeOf N g) (s[(decodeOf N g).length]?)) = playProb β s := by
      calc (∏ g ∈ (decHist s).image (encOf N),
              β.next (decodeOf N g) (s[(decodeOf N g).length]?))
          = ∏ t ∈ decHist s, β.next (decodeOf N (encOf N t))
              (s[(decodeOf N (encOf N t)).length]?) := Finset.prod_image hinj
        _ = ∏ t ∈ decHist s, β.next t (s[t.length]?) := by
            refine Finset.prod_congr rfl fun t ht => ?_
            have htN : t.length ≤ N := le_trans (mem_decHist.mp ht).1.length_le hsN
            rw [decode_enc N htN]
        _ = playProb β s := prod_decHist β s
    have heq : ∀ F, ((if s ∈ (stratOfFun N F).carrier then (1 : ℝ≥0∞) else 0) *
          (if F i0 = o then 1 else 0)) =
        (if ∀ g ∈ insert i0 ((decHist s).image (encOf N)),
          F g = Function.update (fun g => s[(decodeOf N g).length]?) i0 o g
         then 1 else 0) := by
      intro F
      have hJiff : (∀ g ∈ insert i0 ((decHist s).image (encOf N)),
            F g = Function.update (fun g => s[(decodeOf N g).length]?) i0 o g) ↔
          (∀ g ∈ (decHist s).image (encOf N), F g = s[(decodeOf N g).length]?) ∧
            F i0 = o := by
        constructor
        · intro h
          constructor
          · intro g hg
            have hg2 := h g (Finset.mem_insert_of_mem hg)
            have hne : g ≠ i0 := fun he => hi0 (he ▸ hg)
            rwa [hupd_ne _ _ hne] at hg2
          · have h2 := h i0 (Finset.mem_insert_self i0 _)
            rwa [hupd_self] at h2
        · rintro ⟨h1, h2⟩ g hg
          rcases Finset.mem_insert.mp hg with rfl | hg
          · rw [hupd_self]
            exact h2
          · have hne : g ≠ i0 := fun he => hi0 (he ▸ hg)
            rw [hupd_ne _ _ hne]
            exact h1 g hg
      by_cases hc : s ∈ (stratOfFun N F).carrier <;> by_cases ho : F i0 = o
      · rw [if_pos hc, if_pos ho, if_pos (hJiff.mpr ⟨(hiff F).mp hc, ho⟩)]
        simp
      · rw [if_pos hc, if_neg ho, if_neg (fun h => ho (hJiff.mp h).2)]
        simp
      · rw [if_neg hc, if_pos ho,
          if_neg (fun h => hc ((hiff F).mpr (hJiff.mp h).1))]
        simp
      · rw [if_neg hc, if_neg ho,
          if_neg (fun h => hc ((hiff F).mpr (hJiff.mp h).1))]
        simp
    calc (∑' F, prodPMF N β F * ((if s ∈ (stratOfFun N F).carrier then 1 else 0) *
            (if F i0 = o then 1 else 0)))
        = ∑' F, prodPMF N β F *
            (if ∀ g ∈ insert i0 ((decHist s).image (encOf N)),
              F g = Function.update (fun g => s[(decodeOf N g).length]?) i0 o g
             then 1 else 0) :=
          tsum_congr fun F => by rw [heq F]
      _ = ∏ g ∈ insert i0 ((decHist s).image (encOf N)),
            β.next (decodeOf N g)
              (Function.update (fun g => s[(decodeOf N g).length]?) i0 o g) :=
          prodPMF_tsum_ite N β _ _
      _ = playProb β s * β.next (decodeOf N i0) o := by
          rw [Finset.prod_insert hi0, hupd_self]
          have hprodJ : (∏ g ∈ (decHist s).image (encOf N),
                β.next (decodeOf N g)
                  (Function.update (fun g => s[(decodeOf N g).length]?) i0 o g)) =
              ∏ g ∈ (decHist s).image (encOf N),
                β.next (decodeOf N g) (s[(decodeOf N g).length]?) :=
            Finset.prod_congr rfl fun g hg => by
              have hne : g ≠ i0 := fun he => hi0 (he ▸ hg)
              rw [hupd_ne _ _ hne]
          rw [hprodJ, hpp]
          ring

theorem carrier_snoc_O (σ : Strategy A) {s : List A.M} {r : A.M}
    (hrO : A.lab r = Pl.O) (hrpos : s ++ [r] ∈ A.pos) :
    s ++ [r] ∈ σ.carrier ↔ s ∈ σ.carrier := by
  constructor
  · intro h
    exact σ.prefix_closed s (s ++ [r]) ⟨[r], by simp⟩ h
  · intro h
    exact σ.receptive s r h hrO hrpos

open Classical in
theorem playOut_stratOfFun_tsum [Fintype A.M] (β : BehStrategy A) (N : ℕ)
    (hN : ∀ s ∈ A.pos, s.length ≤ N) :
    ∀ (rs s : List A.M), s ∈ A.pos → ∀ p : List A.M,
      (∑' F, (prodPMF N β F * (if s ∈ (stratOfFun N F).carrier then 1 else 0)) *
        playOut (ofStrategy (stratOfFun N F)) s rs p) =
        playProb β s * playOut β s rs p := by
  intro rs
  induction rs with
  | nil =>
    intro s hs p
    have e : ∀ F, playOut (ofStrategy (stratOfFun N F)) s [] p = PMF.pure s p :=
      fun F => by rw [playOut_nil]
    simp_rw [e]
    rw [playOut_nil β s, ENNReal.tsum_mul_right, sum_cons_eq_playProb β N hN hs]
  | cons r rs ih =>
    intro s hs p
    classical
    by_cases hlegal : A.lab r = Pl.O ∧ s ++ [r] ∈ A.pos
    · obtain ⟨hrO, hrpos⟩ := hlegal
      have hrP : ¬A.lab r = Pl.P := by simp [hrO]
      have htN : (s ++ [r]).length ≤ N := hN _ hrpos
      have hptm_t : PlayerToMove A (s ++ [r]) := ptm_snoc s r hrO
      have hper : ∀ F, (prodPMF N β F *
            (if s ∈ (stratOfFun N F).carrier then 1 else 0)) *
            playOut (ofStrategy (stratOfFun N F)) s (r :: rs) p =
          (prodPMF N β F *
            (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
            ((fOfFun N F (s ++ [r])).elim (PMF.pure (s ++ [r]) p)
              (fun a => playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p)) := by
        intro F
        have hcons : (if s ∈ (stratOfFun N F).carrier then (1 : ℝ≥0∞) else 0) =
            (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0) := by
          rw [if_congr (carrier_snoc_O (stratOfFun N F) hrO hrpos).symm rfl rfl]
        rw [hcons]
        by_cases hmem : (s ++ [r]) ∈ (stratOfFun N F).carrier
        · rw [if_pos hmem]
          cases hFv : fOfFun N F (s ++ [r]) with
          | none =>
            have e1 : playOut (ofStrategy (stratOfFun N F)) s (r :: rs) p =
                PMF.pure (s ++ [r]) p := by
              rw [playOut_cons _ s r rs, if_pos ⟨hrO, hrpos⟩,
                ofStrat_stratOfFun_none N F hmem hFv, PMF.pure_bind]
              rfl
            rw [e1]
            rfl
          | some a =>
            by_cases hlegal_a : A.lab a = Pl.P ∧ (s ++ [r]) ++ [a] ∈ A.pos
            · obtain ⟨haP, hapos⟩ := hlegal_a
              have e1 : playOut (ofStrategy (stratOfFun N F)) s (r :: rs) p =
                  playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p := by
                rw [playOut_cons _ s r rs, if_pos ⟨hrO, hrpos⟩,
                  ofStrat_stratOfFun_some N F hmem hFv haP hptm_t hapos, PMF.pure_bind]
                rfl
              rw [e1]
              rfl
            · have hβ0 : β.next (s ++ [r]) (some a) = 0 := by
                by_contra hne
                exact hlegal_a ⟨(β.legal (s ++ [r]) a hne).2.1,
                  (β.legal (s ++ [r]) a hne).2.2 hrpos⟩
              have hν0 : prodPMF N β F = 0 := by
                rw [prodPMF_apply]
                refine Finset.prod_eq_zero (Finset.mem_univ (encOf N (s ++ [r]))) ?_
                have h1 : F (encOf N (s ++ [r])) = some a := by
                  have e := hFv
                  rw [fOfFun_of_le N F htN] at e
                  exact e
                rw [decode_enc N htN, h1, hβ0]
              rw [hν0]
              simp
        · rw [if_neg hmem]
          simp
      have hsplit : ∀ F, (prodPMF N β F *
              (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
              ((fOfFun N F (s ++ [r])).elim (PMF.pure (s ++ [r]) p)
                (fun a => playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p)) =
          (prodPMF N β F *
              (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
              (if F (encOf N (s ++ [r])) = none then PMF.pure (s ++ [r]) p else 0) +
            ∑' a, (prodPMF N β F *
              (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
              (if F (encOf N (s ++ [r])) = some a then
                playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p else 0) := by
        intro F
        have hft : fOfFun N F (s ++ [r]) = F (encOf N (s ++ [r])) :=
          fOfFun_of_le N F htN
        rw [hft]
        cases hFo : F (encOf N (s ++ [r])) with
        | none => simp
        | some a0 =>
          have hsum : (∑' a, (prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                (if (some a0 : Option A.M) = some a then
                  playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p else 0)) =
              (prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a0]) rs p := by
            rw [tsum_eq_single a0]
            · simp
            · intro a ha
              have hne : (some a0 : Option A.M) ≠ some a := by
                intro h
                exact ha (Option.some.inj h).symm
              simp [hne]
          rw [hsum]
          simp
      have hLHS : (∑' F, (prodPMF N β F *
              (if s ∈ (stratOfFun N F).carrier then 1 else 0)) *
              playOut (ofStrategy (stratOfFun N F)) s (r :: rs) p) =
          (∑' F, (prodPMF N β F *
              (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
              (if F (encOf N (s ++ [r])) = none then PMF.pure (s ++ [r]) p else 0)) +
            ∑' a, ∑' F, (prodPMF N β F *
              (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
              (if F (encOf N (s ++ [r])) = some a then
                playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p else 0) := by
        calc (∑' F, (prodPMF N β F *
                (if s ∈ (stratOfFun N F).carrier then 1 else 0)) *
                playOut (ofStrategy (stratOfFun N F)) s (r :: rs) p)
            = ∑' F, ((prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                (if F (encOf N (s ++ [r])) = none then PMF.pure (s ++ [r]) p else 0) +
                ∑' a, (prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                (if F (encOf N (s ++ [r])) = some a then
                  playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p else 0)) :=
              tsum_congr fun F => by rw [hper F, hsplit F]
          _ = (∑' F, (prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                (if F (encOf N (s ++ [r])) = none then PMF.pure (s ++ [r]) p else 0)) +
              ∑' F, ∑' a, (prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                (if F (encOf N (s ++ [r])) = some a then
                  playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p else 0) := by
              simp only [tsum_fintype, Finset.sum_add_distrib]
          _ = (∑' F, (prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                (if F (encOf N (s ++ [r])) = none then PMF.pure (s ++ [r]) p else 0)) +
              ∑' a, ∑' F, (prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                (if F (encOf N (s ++ [r])) = some a then
                  playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p else 0) := by
              rw [ENNReal.tsum_comm]
      have hi0 : encOf N (s ++ [r]) ∉ (decHist (s ++ [r])).image (encOf N) := by
        intro hmem_img
        obtain ⟨u, hu, huenc⟩ := Finset.mem_image.mp hmem_img
        obtain ⟨-, b, hb, -⟩ := mem_decHist.mp hu
        have hlen : u.length < (s ++ [r]).length := by
          have hle := hb.length_le
          simp only [List.length_append, List.length_singleton] at hle ⊢
          omega
        have huN : u.length ≤ N := le_trans hlen.le htN
        have hdec := congrArg (decodeOf N) huenc
        rw [decode_enc N huN, decode_enc N htN] at hdec
        rw [hdec] at hlen
        exact (Nat.lt_irrefl _ hlen).elim
      have hnone : (∑' F, (prodPMF N β F *
            (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
            (if F (encOf N (s ++ [r])) = none then PMF.pure (s ++ [r]) p else 0)) =
          playProb β s * (β.next (s ++ [r]) none * PMF.pure (s ++ [r]) p) := by
        calc (∑' F, (prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                (if F (encOf N (s ++ [r])) = none then PMF.pure (s ++ [r]) p else 0))
            = (∑' F, prodPMF N β F *
                ((if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0) *
                (if F (encOf N (s ++ [r])) = none then 1 else 0))) *
                PMF.pure (s ++ [r]) p := by
              rw [← ENNReal.tsum_mul_right]
              refine tsum_congr fun F => ?_
              by_cases h1 : (s ++ [r]) ∈ (stratOfFun N F).carrier <;>
                by_cases h2 : F (encOf N (s ++ [r])) = none <;> simp [h1, h2]
          _ = playProb β s * (β.next (s ++ [r]) none * PMF.pure (s ++ [r]) p) := by
              rw [sum_cons_enc_eq β N hN hrpos (encOf N (s ++ [r])) none hi0,
                decode_enc N htN, playProb_snoc β s r, if_neg hrP]
              ring
      have hsome : ∀ a, (∑' F, (prodPMF N β F *
              (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
              (if F (encOf N (s ++ [r])) = some a then
                playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p else 0)) =
          playProb β s * (β.next (s ++ [r]) (some a) *
            playOut β (s ++ [r] ++ [a]) rs p) := by
        intro a
        by_cases hβ0 : β.next (s ++ [r]) (some a) = 0
        · rw [hβ0]
          have hterm : ∀ F, (prodPMF N β F *
                (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                (if F (encOf N (s ++ [r])) = some a then
                  playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p else 0) = 0 := by
            intro F
            by_cases hF : F (encOf N (s ++ [r])) = some a
            · have hν0 : prodPMF N β F = 0 := by
                rw [prodPMF_apply]
                refine Finset.prod_eq_zero (Finset.mem_univ (encOf N (s ++ [r]))) ?_
                rw [decode_enc N htN, hF, hβ0]
              simp [hν0]
            · simp [hF]
          simp only [hterm, tsum_zero, zero_mul, mul_zero]
        · obtain ⟨-, haP, hapos_imp⟩ := β.legal (s ++ [r]) a hβ0
          have hapos : (s ++ [r]) ++ [a] ∈ A.pos := hapos_imp hrpos
          have hcons_a : ∀ F, (if (s ++ [r]) ∈ (stratOfFun N F).carrier
                then (1 : ℝ≥0∞) else 0) *
                (if F (encOf N (s ++ [r])) = some a then 1 else 0) =
              (if (s ++ [r] ++ [a]) ∈ (stratOfFun N F).carrier then 1 else 0) := by
            intro F
            have hiffa : ((s ++ [r] ++ [a]) ∈ (stratOfFun N F).carrier) ↔
                ((s ++ [r]) ∈ (stratOfFun N F).carrier ∧
                  fOfFun N F (s ++ [r]) = some a) := by
              constructor
              · intro hmem'
                refine ⟨(stratOfFun N F).prefix_closed _ _ (prefix_snoc_self (s ++ [r]) a)
                  hmem', ?_⟩
                exact (hmem'.2 (s ++ [r]) a ⟨[], by simp⟩ haP).2
              · rintro ⟨hmem, hF⟩
                refine ⟨hapos, fun u b hub hbP => ?_⟩
                rcases prefix_snoc_cases hub with h | h
                · exact hmem.2 u b h hbP
                · obtain ⟨rfl, rfl⟩ := append_inj_snoc h
                  exact ⟨hptm_t, hF⟩
            have hft : fOfFun N F (s ++ [r]) = F (encOf N (s ++ [r])) :=
              fOfFun_of_le N F htN
            by_cases hc : (s ++ [r]) ∈ (stratOfFun N F).carrier <;>
              by_cases hFa : F (encOf N (s ++ [r])) = some a
            · rw [if_pos hc, if_pos hFa,
                if_pos (hiffa.mpr ⟨hc, by rw [hft]; exact hFa⟩)]
              simp
            · rw [if_pos hc, if_neg hFa,
                if_neg (fun h => hFa (by rw [← hft]; exact (hiffa.mp h).2))]
              simp
            · rw [if_neg hc, if_pos hFa,
                if_neg (fun h => hc (hiffa.mp h).1)]
              simp
            · rw [if_neg hc, if_neg hFa,
                if_neg (fun h => hc (hiffa.mp h).1)]
              simp
          calc (∑' F, (prodPMF N β F *
                  (if (s ++ [r]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                  (if F (encOf N (s ++ [r])) = some a then
                    playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p else 0))
              = ∑' F, (prodPMF N β F *
                  (if (s ++ [r] ++ [a]) ∈ (stratOfFun N F).carrier then 1 else 0)) *
                  playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p := by
                refine tsum_congr fun F => ?_
                by_cases hFa : F (encOf N (s ++ [r])) = some a
                · rw [if_pos hFa]
                  have e := hcons_a F
                  rw [if_pos hFa, mul_one] at e
                  exact congrArg (fun x => (prodPMF N β F * x) *
                    playOut (ofStrategy (stratOfFun N F)) (s ++ [r] ++ [a]) rs p) e
                · rw [if_neg hFa]
                  have e := hcons_a F
                  rw [if_neg hFa, mul_zero] at e
                  rw [← e]
                  simp
            _ = playProb β s * (β.next (s ++ [r]) (some a) *
                  playOut β (s ++ [r] ++ [a]) rs p) := by
                rw [ih (s ++ [r] ++ [a]) hapos p, playProb_snoc β (s ++ [r]) a,
                  if_pos haP, playProb_snoc β s r, if_neg hrP]
                simp only [← mul_assoc, mul_one]
      have hβsplit : playOut β s (r :: rs) p =
          β.next (s ++ [r]) none * PMF.pure (s ++ [r]) p +
            ∑ a ∈ Finset.univ, β.next (s ++ [r]) (some a) *
              playOut β (s ++ [r] ++ [a]) rs p := by
        rw [playOut_cons β s r rs, if_pos ⟨hrO, hrpos⟩, PMF.bind_apply, tsum_fintype,
          Fintype.sum_option]
        exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => rfl)
      rw [hLHS, hnone]
      simp_rw [hsome]
      rw [hβsplit, mul_add, Finset.mul_sum, tsum_fintype]
    · have e1 : playOut β s (r :: rs) p = PMF.pure s p := by
        rw [playOut_cons β s r rs, if_neg hlegal]
      have e2 : ∀ F, playOut (ofStrategy (stratOfFun N F)) s (r :: rs) p =
          PMF.pure s p :=
        fun F => by rw [playOut_cons _ s r rs, if_neg hlegal]
      rw [e1]
      simp_rw [e2]
      rw [ENNReal.tsum_mul_right, sum_cons_eq_playProb β N hN hs]

theorem tsum_map_mul {α β : Type*} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ∑' t, p t * f (g t) = ∑' u, (p.map g) u * f u := by
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun t => ?_
  rw [tsum_eq_single (g t) (fun u hu => by rw [if_neg hu, zero_mul])]
  simp

open Classical in
theorem kuhn_beh_to_mixed [Fintype A.M] (β : BehStrategy A) (N : ℕ)
    (hN : ∀ s ∈ A.pos, s.length ≤ N) :
    ∃ μ : PMF (Strategy A), ∀ rs p : List A.M,
      playOut β [] rs p = ∑' σ, μ σ * playOut (ofStrategy σ) [] rs p := by
  classical
  refine ⟨(prodPMF N β).map (stratOfFun N), fun rs p => ?_⟩
  have h := playOut_stratOfFun_tsum β N hN rs [] A.nil_mem p
  rw [playProb_nil, one_mul] at h
  rw [← h]
  have h1 : ∀ F, (if ([] : List A.M) ∈ (stratOfFun N F).carrier then (1 : ℝ≥0∞)
      else 0) = 1 := fun F => if_pos (stratOfFun N F).nil_mem
  simp_rw [h1, mul_one]
  exact tsum_map_mul (prodPMF N β) (stratOfFun N)
    (fun σ => playOut (ofStrategy σ) [] rs p)

end KuhnHelpers


end AJGames

open AJGames

/-- **Kuhn's theorem for finite AJ games.** In a game with finitely many moves and plays of bounded
length, every behaviour strategy has a mixed strategy (a probability distribution on deterministic
strategies) with the same play-out distribution against every Opponent script, and every mixed
strategy has an equivalent behaviour strategy. -/
theorem solution {A : Game.{u}} [Finite A.M] (hfin : ∃ N : ℕ, ∀ s ∈ A.pos, s.length ≤ N) :
    (∀ β : BehStrategy A, ∃ μ : PMF (Strategy A), ∀ rs p : List A.M,
      playOut β [] rs p = ∑' σ, μ σ * playOut (ofStrategy σ) [] rs p) ∧
    (∀ μ : PMF (Strategy A), ∃ β : BehStrategy A, ∀ rs p : List A.M,
      playOut β [] rs p = ∑' σ, μ σ * playOut (ofStrategy σ) [] rs p) := by
  obtain ⟨N, hN⟩ := hfin
  haveI : Fintype A.M := Fintype.ofFinite A.M
  exact ⟨fun β => kuhn_beh_to_mixed β N hN, fun μ => kuhn_mixed_to_beh μ⟩
