-- Prove2me | solution 5 for Kyprianou.Ch01.firstNegativePassageMeasurable
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-11-28T09:21:33.188208+00:00
-- url     : https://prove2.me/submissions/a96603ca-4635-413c-a5de-f54f5e7229a3

import Mathlib
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
open Classical Set Function Topology List MeasureTheory Filter ProbabilityTheory Kyprianou.Ch01
open scoped NNReal ENNReal
set_option autoImplicit false

/-!
# Suslin counterexample (wormhole: math.LO / math.GN → math.PR)

Target `7042149d`: Borel `E ⊆ ℝ × ℝ≥0` with non-Borel projection.

Milestone spine (Alpöge wormhole):
1. Baire cylinders are clopen; tree bodies are closed.
2. Every closed set in `ℕ → ℕ` is a tree body.
3. Universal closed set in `(ℕ → ℕ) × (ℕ → ℕ)`.
4. Universal analytic set via pairing homeomorphism.
5. Diagonal ⇒ analytic non-Borel subset of `ℕ → ℕ`.
6. Push forward by Borel embeddings into `ℝ × ℝ≥0`.
-/

/-- Cylinder of Baire sequences extending a finite prefix. -/
def baireCylinder (σ : List ℕ) : Set (ℕ → ℕ) :=
  { α | ∀ i (hi : i < σ.length), α i = σ.get ⟨i, hi⟩ }

lemma isOpen_baire_apply_eq (i : ℕ) (a : ℕ) : IsOpen {α : ℕ → ℕ | α i = a} := by
  change IsOpen ((fun α : ℕ → ℕ => α i) ⁻¹' ({a} : Set ℕ))
  exact (continuous_apply i).isOpen_preimage _ (isOpen_discrete _)

lemma isClosed_baire_apply_eq (i : ℕ) (a : ℕ) : IsClosed {α : ℕ → ℕ | α i = a} :=
  isClosed_eq (continuous_apply i) continuous_const

lemma baireCylinder_eq_iInter (σ : List ℕ) :
    baireCylinder σ = ⋂ i : Fin σ.length, {α : ℕ → ℕ | α i.1 = σ.get i} := by
  ext α
  simp only [baireCylinder, mem_iInter]
  constructor
  · intro h i; exact h i.1 i.isLt
  · intro h i hi; exact h ⟨i, hi⟩

lemma isClopen_baireCylinder (σ : List ℕ) : IsClopen (baireCylinder σ) := by
  rw [baireCylinder_eq_iInter]
  refine ⟨isClosed_iInter fun i => isClosed_baire_apply_eq _ _,
    isOpen_iInter_of_finite fun i => isOpen_baire_apply_eq _ _⟩

lemma isOpen_of_prefix_predicate (n : ℕ) (P : List ℕ → Prop) :
    IsOpen {α : ℕ → ℕ | P (List.ofFn fun i : Fin n => α i)} := by
  let Goods := {σ : List ℕ | σ.length = n ∧ P σ}
  have hEq :
      {α : ℕ → ℕ | P (List.ofFn fun i : Fin n => α i)} =
        ⋃ σ ∈ Goods, baireCylinder σ := by
    ext α
    constructor
    · intro hP
      refine mem_iUnion.2 ⟨List.ofFn fun i : Fin n => α i,
        mem_iUnion.2 ⟨⟨List.length_ofFn, hP⟩, ?_⟩⟩
      intro i hi; simp
    · intro h
      obtain ⟨σ, hσ⟩ := mem_iUnion.1 h
      obtain ⟨hmem, hα⟩ := mem_iUnion.1 hσ
      obtain ⟨hlen, hPσ⟩ := hmem
      have heq : List.ofFn (fun i : Fin n => α i) = σ := by
        apply List.ext_get
        · simp [hlen]
        · intro i hi hi'
          have := hα i (by simpa [hlen] using hi')
          simp [this]
      simpa [heq] using hPσ
  rw [hEq]
  exact isOpen_biUnion fun σ _ => (isClopen_baireCylinder σ).2

lemma isClopen_of_prefix_predicate (n : ℕ) (P : List ℕ → Prop) :
    IsClopen {α : ℕ → ℕ | P (List.ofFn fun i : Fin n => α i)} := by
  refine ⟨?_, isOpen_of_prefix_predicate n P⟩
  have : {α : ℕ → ℕ | P (List.ofFn fun i : Fin n => α i)}ᶜ =
      {α : ℕ → ℕ | ¬ P (List.ofFn fun i : Fin n => α i)} := by
    ext; simp
  refine isOpen_compl_iff.mp ?_
  rw [this]
  exact isOpen_of_prefix_predicate n (fun σ => ¬ P σ)

/-- Body of a coded tree: all finite prefixes are accepted by `c`. -/
def treeBody (c : ℕ → Bool) : Set (ℕ → ℕ) :=
  { α | ∀ n, c (Encodable.encode (List.ofFn fun i : Fin n => α i)) = true }

lemma isClosed_treeBody (c : ℕ → Bool) : IsClosed (treeBody c) := by
  have hEq :
      treeBody c =
        ⋂ n, {α | c (Encodable.encode (List.ofFn fun i : Fin n => α i)) = true} := by
    ext α; simp [treeBody, mem_iInter]
  rw [hEq]
  exact isClosed_iInter fun n =>
    (isClopen_of_prefix_predicate n (fun σ => c (Encodable.encode σ) = true)).1

/-- Classical code of a set of Baire sequences. -/
noncomputable def codeOfSet (F : Set (ℕ → ℕ)) : ℕ → Bool := fun n =>
  match Encodable.decode (α := List ℕ) n with
  | some σ => if (F ∩ baireCylinder σ).Nonempty then true else false
  | none => false

lemma isOpen_cylinder_prefix (n : ℕ) (α : ℕ → ℕ) :
    IsOpen {β : ℕ → ℕ | ∀ i < n, β i = α i} := by
  have h :
      {β : ℕ → ℕ | ∀ i < n, β i = α i} =
        ⋂ i : Fin n, {β : ℕ → ℕ | β i.1 = α i.1} := by
    ext β
    simp only [mem_iInter]
    constructor
    · intro h i; exact h i.1 i.isLt
    · intro h i hi; exact h ⟨i, hi⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_baire_apply_eq _ _

lemma mem_nhds_cylinder_prefix (n : ℕ) (α : ℕ → ℕ) :
    {β : ℕ → ℕ | ∀ i < n, β i = α i} ∈ 𝓝 α :=
  (isOpen_cylinder_prefix n α).mem_nhds (by intro i hi; rfl)

lemma mem_closure_iff_forall_cylinder (F : Set (ℕ → ℕ)) (α : ℕ → ℕ) :
    α ∈ closure F ↔ ∀ n : ℕ, (F ∩ {β | ∀ i < n, β i = α i}).Nonempty := by
  constructor
  · intro hα n
    have := mem_closure_iff_nhds.1 hα _ (mem_nhds_cylinder_prefix n α)
    exact this.mono fun _ hx => ⟨hx.2, hx.1⟩
  · intro h
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, u, hu, hsub⟩ := ht
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ I, i < n := by
      obtain ⟨m, hm⟩ := hI.bddAbove
      exact ⟨m + 1, fun i hi => Nat.lt_succ_of_le (hm hi)⟩
    obtain ⟨β, hβF, hβpref⟩ := h n
    refine ⟨β, hsub fun i hi => ?_, hβF⟩
    have hβα : β i = α i := hβpref i (hn i hi)
    have hαu : α i ∈ u i := mem_of_mem_nhds (hu i)
    simpa [hβα] using hαu

lemma mem_of_isClosed_iff_forall_cylinder {F : Set (ℕ → ℕ)} (hF : IsClosed F) (α : ℕ → ℕ) :
    α ∈ F ↔ ∀ n : ℕ, (F ∩ {β | ∀ i < n, β i = α i}).Nonempty := by
  constructor
  · intro hα n; exact ⟨α, hα, fun i _ => rfl⟩
  · intro h
    have : α ∈ closure F := (mem_closure_iff_forall_cylinder F α).2 h
    rwa [hF.closure_eq] at this

lemma baireCylinder_ofFn (α : ℕ → ℕ) (n : ℕ) :
    baireCylinder (List.ofFn fun i : Fin n => α i) = {β | ∀ i < n, β i = α i} := by
  ext β
  simp only [baireCylinder, mem_setOf]
  constructor
  · intro h i hi
    simpa using h i (by simpa using hi)
  · intro h i hi
    simpa using h i (by simpa using hi)

lemma codeOfSet_encode_eq_true_iff {F : Set (ℕ → ℕ)} {σ : List ℕ} :
    codeOfSet F (Encodable.encode σ) = true ↔ (F ∩ baireCylinder σ).Nonempty := by
  simp [codeOfSet]

/-- Milestone (2): closed sets are tree bodies. -/
lemma treeBody_codeOfSet_of_isClosed {F : Set (ℕ → ℕ)} (hF : IsClosed F) :
    treeBody (codeOfSet F) = F := by
  ext α
  constructor
  · intro hα
    refine (mem_of_isClosed_iff_forall_cylinder hF α).2 fun n => ?_
    have hcode : codeOfSet F (Encodable.encode (List.ofFn fun i : Fin n => α i)) = true :=
      hα n
    have hne : (F ∩ baireCylinder (List.ofFn fun i : Fin n => α i)).Nonempty :=
      codeOfSet_encode_eq_true_iff.1 hcode
    simpa [baireCylinder_ofFn] using hne
  · intro hα n
    refine codeOfSet_encode_eq_true_iff.2 ?_
    exact ⟨α, hα, by
      intro i hi
      simp [List.get_eq_getElem, List.getElem_ofFn]⟩

/-- Decode a Baire sequence as a Bool-code. -/
def decodeBool (γ : ℕ → ℕ) : ℕ → Bool := fun n => decide (γ n = 0)

lemma continuous_decodeBool : Continuous decodeBool := by
  refine continuous_pi fun n => continuous_discrete_rng.2 fun b => ?_
  cases b with
  | true =>
    change IsOpen {γ : ℕ → ℕ | decide (γ n = 0) = true}
    simpa [decide_eq_true_iff] using isOpen_baire_apply_eq n 0
  | false =>
    change IsOpen {γ : ℕ → ℕ | decide (γ n = 0) = false}
    have : {γ : ℕ → ℕ | decide (γ n = 0) = false} = {γ : ℕ → ℕ | γ n ≠ 0} := by
      ext γ; simp [decide_eq_false_iff_not]
    rw [this]
    exact isOpen_ne_fun (continuous_apply n) continuous_const

lemma continuous_encode_prefix (k : ℕ) :
    Continuous fun α : ℕ → ℕ => Encodable.encode (List.ofFn fun i : Fin k => α i) := by
  refine continuous_discrete_rng.2 fun n => ?_
  change IsOpen {α : ℕ → ℕ | Encodable.encode (List.ofFn fun i : Fin k => α i) = n}
  simpa using isOpen_of_prefix_predicate k (fun σ => Encodable.encode σ = n)

lemma continuous_uncurry_nat_apply {X : Type*} [TopologicalSpace X] :
    Continuous fun p : (ℕ → X) × ℕ => p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hf : ContinuousAt (fun q : (ℕ → X) × ℕ => q.1 p.2) p :=
    ((continuous_apply p.2).comp continuous_fst).continuousAt
  have heq : (fun q : (ℕ → X) × ℕ => q.1 p.2) =ᶠ[𝓝 p] (fun q => q.1 q.2) := by
    have hU : IsOpen (Prod.snd ⁻¹' ({p.2} : Set ℕ) : Set ((ℕ → X) × ℕ)) :=
      continuous_snd.isOpen_preimage _ (isOpen_discrete _)
    refine eventually_nhds_iff.2 ⟨Prod.snd ⁻¹' ({p.2} : Set ℕ), ?_, hU, rfl⟩
    intro q hq
    dsimp; rw [show q.2 = p.2 from hq]
  exact ContinuousAt.congr hf heq

lemma continuous_eval_encode_prefix (k : ℕ) :
    Continuous fun p : (ℕ → ℕ) × (ℕ → ℕ) =>
      p.1 (Encodable.encode (List.ofFn fun i : Fin k => p.2 i)) :=
  continuous_uncurry_nat_apply.comp
    (continuous_fst.prodMk ((continuous_encode_prefix k).comp continuous_snd))

/-- Universal closed set: sections are tree bodies of decoded codes. -/
def universalClosed : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  { p | p.2 ∈ treeBody (decodeBool p.1) }

theorem isClosed_universalClosed : IsClosed universalClosed := by
  have hEq :
      universalClosed =
        ⋂ k : ℕ, {p : (ℕ → ℕ) × (ℕ → ℕ) |
          p.1 (Encodable.encode (List.ofFn fun i : Fin k => p.2 i)) = 0} := by
    ext p
    simp only [universalClosed, treeBody, mem_iInter, mem_setOf, decodeBool, decide_eq_true_iff]
  rw [hEq]
  exact isClosed_iInter fun k => isClosed_eq (continuous_eval_encode_prefix k) continuous_const

/-- Every closed set appears as a section of `universalClosed`. -/
lemma exists_section_universalClosed {F : Set (ℕ → ℕ)} (hF : IsClosed F) :
    ∃ γ : ℕ → ℕ, F = {α | (γ, α) ∈ universalClosed} := by
  refine ⟨fun n => if codeOfSet F n then 0 else 1, ?_⟩
  ext α
  have hdecode : decodeBool (fun n => if codeOfSet F n then 0 else 1) = codeOfSet F := by
    funext n
    simp only [decodeBool]
    split_ifs <;> simp_all
  change α ∈ F ↔ α ∈ treeBody (decodeBool fun n => if codeOfSet F n then 0 else 1)
  rw [hdecode, treeBody_codeOfSet_of_isClosed hF]

/-- Pairing homeomorphism `(ℕ → ℕ) × (ℕ → ℕ) ≃ₜ (ℕ → ℕ)`. -/
noncomputable def baireProdHomeomorph : (ℕ → ℕ) × (ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
  (Homeomorph.sumArrowHomeomorphProdArrow (ι := ℕ) (ι' := ℕ) (X := ℕ)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ : ℕ => ℕ) Equiv.natSumNatEquivNat)

/-- Universal analytic set: `α` is in the `γ`-section iff some paired code lies in the
`γ`-section of `universalClosed`. -/
def universalAnalytic : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  { p | ∃ β : ℕ → ℕ, (p.1, baireProdHomeomorph (β, p.2)) ∈ universalClosed }

lemma analyticSet_section_universalAnalytic (γ : ℕ → ℕ) :
    AnalyticSet {α : ℕ → ℕ | (γ, α) ∈ universalAnalytic} := by
  let F : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    { q | (γ, baireProdHomeomorph q) ∈ universalClosed }
  have hFcl : IsClosed F := by
    have hcont : Continuous fun q : (ℕ → ℕ) × (ℕ → ℕ) =>
        (γ, baireProdHomeomorph q) :=
      Continuous.prodMk continuous_const baireProdHomeomorph.continuous
    exact isClosed_universalClosed.preimage hcont
  have hEq : {α : ℕ → ℕ | (γ, α) ∈ universalAnalytic} = Prod.snd '' F := by
    ext α
    constructor
    · intro h
      obtain ⟨β, hβ⟩ := h
      exact ⟨(β, α), hβ, rfl⟩
    · intro h
      obtain ⟨q, hq, rfl⟩ := h
      exact ⟨q.1, hq⟩
  rw [hEq, image_eq_range]
  have : PolishSpace F := hFcl.polishSpace
  exact analyticSet_range_of_polishSpace (continuous_snd.comp continuous_subtype_val)

/-- Every analytic set is a section of `universalAnalytic`. -/
theorem exists_section_universalAnalytic {A : Set (ℕ → ℕ)} (hA : AnalyticSet A) :
    ∃ γ : ℕ → ℕ, A = {α | (γ, α) ∈ universalAnalytic} := by
  rw [AnalyticSet] at hA
  rcases hA with hEmp | ⟨f, hf, hr⟩
  · -- empty set: code empty closed set in Baire space
    obtain ⟨γ, hγ⟩ := exists_section_universalClosed isClosed_empty (F := (∅ : Set (ℕ → ℕ)))
    refine ⟨γ, ?_⟩
    subst hEmp
    ext α
    constructor
    · intro h; exact h.elim
    · intro ⟨β, hβ⟩
      have : baireProdHomeomorph (β, α) ∈ (∅ : Set (ℕ → ℕ)) := by
        have : baireProdHomeomorph (β, α) ∈ {δ | (γ, δ) ∈ universalClosed} := hβ
        rwa [← hγ] at this
      exact this.elim
  · -- A = range f: closed graph → paired closed set → UC section
    let G : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {q | q.2 = f q.1}
    have hGcl : IsClosed G := isClosed_eq continuous_snd (hf.comp continuous_fst)
    let G' : Set (ℕ → ℕ) := baireProdHomeomorph '' G
    have hG'cl : IsClosed G' := baireProdHomeomorph.isClosedMap G hGcl
    obtain ⟨γ0, hγ0⟩ := exists_section_universalClosed hG'cl
    refine ⟨γ0, ?_⟩
    ext α
    constructor
    · intro hAα
      obtain ⟨β, hβ⟩ := mem_range.1 (hr ▸ hAα)
      refine ⟨β, ?_⟩
      have hG : (β, α) ∈ G := hβ.symm
      have hG' : baireProdHomeomorph (β, α) ∈ G' := ⟨(β, α), hG, rfl⟩
      have : baireProdHomeomorph (β, α) ∈ {δ | (γ0, δ) ∈ universalClosed} := by
        rwa [← hγ0]
      exact this
    · intro h
      obtain ⟨β, hβ⟩ := h
      have hG' : baireProdHomeomorph (β, α) ∈ G' := by
        have : baireProdHomeomorph (β, α) ∈ {δ | (γ0, δ) ∈ universalClosed} := hβ
        rwa [← hγ0] at this
      obtain ⟨q, hqG, hq⟩ := hG'
      have hq' : q = (β, α) := baireProdHomeomorph.injective hq
      have : α = f β := by
        have : q.2 = f q.1 := hqG
        simpa [hq'] using this
      exact hr ▸ mem_range.2 ⟨β, this.symm⟩

/-- Milestone (4–5): analytic non-Borel set via Suslin diagonal. -/
theorem exists_analytic_not_measurable_baire :
    ∃ A : Set (ℕ → ℕ), AnalyticSet A ∧ ¬ MeasurableSet A := by
  let A : Set (ℕ → ℕ) := {α | (α, α) ∈ universalAnalytic}
  have hAan : AnalyticSet A := by
    let F : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
      { q | (q.2, baireProdHomeomorph (q.1, q.2)) ∈ universalClosed }
    have hFcl : IsClosed F := by
      have hcont : Continuous fun q : (ℕ → ℕ) × (ℕ → ℕ) =>
          (q.2, baireProdHomeomorph (q.1, q.2)) :=
        Continuous.prodMk continuous_snd
          (baireProdHomeomorph.continuous.comp (Continuous.prodMk continuous_fst continuous_snd))
      exact isClosed_universalClosed.preimage hcont
    have hEq : A = Prod.snd '' F := by
      ext α
      constructor
      · intro h
        obtain ⟨β, hβ⟩ := h
        exact ⟨(β, α), hβ, rfl⟩
      · intro h
        obtain ⟨q, hq, rfl⟩ := h
        exact ⟨q.1, hq⟩
    rw [hEq, image_eq_range]
    have : PolishSpace F := hFcl.polishSpace
    exact analyticSet_range_of_polishSpace (continuous_snd.comp continuous_subtype_val)
  refine ⟨A, hAan, fun hAmeas => ?_⟩
  have hAc : AnalyticSet Aᶜ := (hAmeas.compl).analyticSet
  obtain ⟨γ, hγ⟩ := exists_section_universalAnalytic hAc
  have hiff : γ ∈ Aᶜ ↔ γ ∈ A := by
    constructor
    · intro h
      change (γ, γ) ∈ universalAnalytic
      have : γ ∈ {α | (γ, α) ∈ universalAnalytic} := by rwa [← hγ]
      exact this
    · intro h
      have : γ ∈ {α | (γ, α) ∈ universalAnalytic} := h
      rwa [← hγ] at this
  have hnot : (¬ γ ∈ A ↔ γ ∈ A) := (mem_compl_iff A γ).symm.trans hiff
  rcases Classical.em (γ ∈ A) with hγA | hγA
  · exact (hnot.mpr hγA) hγA
  · exact hγA (hnot.mp hγA)

/-- Milestone: closed set in Baire² with non-Borel projection. -/
theorem exists_closed_nonmeasurable_fst_image_baire :
    ∃ F : Set ((ℕ → ℕ) × (ℕ → ℕ)),
      IsClosed F ∧ ¬ MeasurableSet (Prod.fst '' F) := by
  obtain ⟨A, hAan, hA⟩ := exists_analytic_not_measurable_baire
  rw [AnalyticSet] at hAan
  rcases hAan with hEmp | ⟨f, hf, hr⟩
  · exact absurd (by simpa [hEmp] using MeasurableSet.empty) hA
  · let F : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {p | p.1 = f p.2}
    have hFcl : IsClosed F := isClosed_eq continuous_fst (hf.comp continuous_snd)
    have hproj : Prod.fst '' F = A := by
      rw [← hr]
      ext α
      constructor
      · intro h
        obtain ⟨p, hp, rfl⟩ := h
        exact ⟨p.2, hp.symm⟩
      · intro h
        obtain ⟨β, rfl⟩ := h
        exact ⟨(f β, β), rfl, rfl⟩
    exact ⟨F, hFcl, by simpa [hproj] using hA⟩

/-- Borel embedding `ℕ → ℕ → ℝ`. -/
noncomputable def embedBaireReal : (ℕ → ℕ) → ℝ := embeddingReal (ℕ → ℕ)

lemma measurableEmbedding_embedBaireReal : MeasurableEmbedding embedBaireReal :=
  measurableEmbedding_embeddingReal (ℕ → ℕ)

/-- Injective embedding of Baire space into `ℝ≥0` via `exp`. -/
noncomputable def embedBaireNNReal : (ℕ → ℕ) → ℝ≥0 :=
  fun α => ⟨Real.exp (embedBaireReal α), (Real.exp_pos _).le⟩

lemma measurableEmbedding_embedBaireNNReal : MeasurableEmbedding embedBaireNNReal := by
  have hmeas : Measurable embedBaireNNReal :=
    (Real.continuous_exp.measurable.comp measurableEmbedding_embedBaireReal.measurable).subtype_mk
  have hinj : Injective embedBaireNNReal := by
    intro a b h
    have hexp : Real.exp (embedBaireReal a) = Real.exp (embedBaireReal b) := by
      change (embedBaireNNReal a : ℝ) = embedBaireNNReal b
      exact congrArg NNReal.toReal h
    exact measurableEmbedding_embedBaireReal.injective (Real.exp_injective hexp)
  exact hmeas.measurableEmbedding hinj

/-- Product measurable embedding into `ℝ × ℝ≥0`. -/
noncomputable def embedBaireProd : (ℕ → ℕ) × (ℕ → ℕ) → ℝ × ℝ≥0 :=
  Prod.map embedBaireReal embedBaireNNReal

lemma measurableEmbedding_embedBaireProd : MeasurableEmbedding embedBaireProd :=
  MeasurableEmbedding.prodMap measurableEmbedding_embedBaireReal
    measurableEmbedding_embedBaireNNReal

/-- Suslin CE inlined for the parent disproof (cannot import Theorems). -/
theorem exists_measurableSet_nonmeasurable_fst_image_inline :
    ∃ E : Set (ℝ × ℝ≥0), MeasurableSet E ∧ ¬ MeasurableSet (Prod.fst '' E) := by
  obtain ⟨F, hFcl, hF⟩ := exists_closed_nonmeasurable_fst_image_baire
  let E : Set (ℝ × ℝ≥0) := embedBaireProd '' F
  refine ⟨E, measurableEmbedding_embedBaireProd.measurableSet_image.2 hFcl.measurableSet, ?_⟩
  intro hE
  have hproj : Prod.fst '' E = embedBaireReal '' (Prod.fst '' F) := by
    ext x; constructor
    · rintro ⟨⟨y, t⟩, ⟨p, hpF, hΦ⟩, rfl⟩
      refine ⟨p.1, ⟨p, hpF, rfl⟩, congrArg Prod.fst hΦ⟩
    · rintro ⟨α, ⟨p, hpF, hp⟩, hα⟩
      subst hp
      exact ⟨embedBaireProd p, ⟨p, hpF, rfl⟩, hα⟩
  have : MeasurableSet (Prod.fst '' F) :=
    (measurableEmbedding_embedBaireReal.measurableSet_image).1 (by simpa [hproj] using hE)
  exact hF this


/-- Encode a Borel plane set as a jointly measurable ±1 path. -/
noncomputable def pathOfSet (E : Set (ℝ × ℝ≥0)) : ℝ≥0 → ℝ → ℤ :=
  fun t ω => if (ω, t) ∈ E then (-1 : ℤ) else 1

lemma measurable_pathOfSet {E : Set (ℝ × ℝ≥0)} (hE : MeasurableSet E) :
    Measurable (fun p : ℝ × ℝ≥0 => pathOfSet E p.2 p.1) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  simpa [Set.preimage] using hE

lemma pathOfSet_lt_zero_iff (E : Set (ℝ × ℝ≥0)) (t : ℝ≥0) (ω : ℝ) :
    pathOfSet E t ω < 0 ↔ (ω, t) ∈ E := by
  unfold pathOfSet
  split_ifs with h <;> simp [h]

lemma measurableSet_zero_slice {E0 : Set (ℝ × ℝ≥0)} (hE0 : MeasurableSet E0) :
    MeasurableSet {ω : ℝ | (ω, (0 : ℝ≥0)) ∈ E0} := by
  let ι : ℝ → ℝ × ℝ≥0 := fun x => (x, 0)
  have hι : Measurable ι := Measurable.prodMk measurable_id measurable_const
  change MeasurableSet (ι ⁻¹' E0)
  exact hE0.preimage hι

/-- Parent disproof `d9fd0249`. -/
theorem solution
    (h : ∀ {Ω : Type} [MeasurableSpace Ω]
        (X : ℝ≥0 → Ω → ℤ)
        (_hX : Measurable (fun p : Ω × ℝ≥0 => X p.2 p.1)),
        Measurable (fun ω : Ω => firstNegativePassage X ω)) :
    False := by
  obtain ⟨E0, hE0, hproj0⟩ := exists_measurableSet_nonmeasurable_fst_image_inline
  have hX : Measurable (fun p : ℝ × ℝ≥0 => pathOfSet E0 p.2 p.1) :=
    measurable_pathOfSet hE0
  have hτ : Measurable (fun ω : ℝ => firstNegativePassage (pathOfSet E0) ω) :=
    h (pathOfSet E0) hX
  let Neg : Set ℝ := {ω | firstNegativePassage (pathOfSet E0) ω ≠ ⊤}
  have hNeg : MeasurableSet Neg :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl).preimage hτ
  have hNeg_eq : Neg = {ω : ℝ | ∃ t : ℝ≥0, 0 < t ∧ (ω, t) ∈ E0} := by
    ext ω
    constructor
    · intro hω
      change firstNegativePassage (pathOfSet E0) ω ≠ ⊤ at hω
      unfold firstNegativePassage at hω
      by_cases hex : ∃ t : ℝ≥0, 0 < t ∧ pathOfSet E0 t ω < 0
      · obtain ⟨t, ht0, ht⟩ := hex
        exact ⟨t, ht0, (pathOfSet_lt_zero_iff _ _ _).1 ht⟩
      · simp [hex] at hω
    · intro ⟨t, ht0, ht⟩
      change firstNegativePassage (pathOfSet E0) ω ≠ ⊤
      unfold firstNegativePassage
      have hex : ∃ u : ℝ≥0, 0 < u ∧ pathOfSet E0 u ω < 0 :=
        ⟨t, ht0, (pathOfSet_lt_zero_iff _ _ _).2 ht⟩
      simpa [hex] using (WithTop.coe_ne_top : ((sInf {u : ℝ≥0 | 0 < u ∧ pathOfSet E0 u ω < 0} : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤)
  have hproj_decomp :
      Prod.fst '' E0 = Neg ∪ {ω : ℝ | (ω, (0 : ℝ≥0)) ∈ E0} := by
    ext ω
    constructor
    · rintro ⟨⟨x, t⟩, hp, rfl⟩
      by_cases ht : 0 < t
      · left
        rw [hNeg_eq]
        exact ⟨t, ht, hp⟩
      · have ht0 : t = 0 := le_antisymm (not_lt.1 ht) bot_le
        subst ht0
        exact Or.inr hp
    · rintro (hN | h0)
      · rw [hNeg_eq] at hN
        obtain ⟨t, ht0, ht⟩ := hN
        exact ⟨(ω, t), ht, rfl⟩
      · exact ⟨(ω, 0), h0, rfl⟩
  have : MeasurableSet (Prod.fst '' E0) := by
    rw [hproj_decomp]
    exact hNeg.union (measurableSet_zero_slice hE0)
  exact hproj0 this
