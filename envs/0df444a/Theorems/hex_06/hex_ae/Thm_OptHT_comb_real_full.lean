-- Prove2me | Theorems.hex_06.hex_ae.Thm_OptHT_comb_real_full
-- name    : OptHT.comb_real_full
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T12:31:24.555157+00:00
-- url     : https://prove2.me/theorems/06ae712a-bf79-5754-a2f6-d73854dd1312
-- title:
--   CombHT security, step 2: real run vs full-spec mixture
-- statement:
--   (step 2). Under the same hypotheses plus the Extract-side geometry (source map
--   `ι` injective onto the extract layout), the real experiment is `(3·del140 + Pr[¬GLoad])`-close to the
--   explicit full-spec mixture: on good latents, a uniform input permutation `π` followed by the law
--   `Sfull` built from the sub-table specifications (stash sets clipped to their bounds), on bad latents
--   any `Y`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (Theorem 8.8, CombHT); intermediate lemma of the comb_ht_x proof

import Mathlib
import Definitions.hex_4f.hex_5a.Def_OblivHTSpec
import Definitions.hex_9e.hex_cc.Def_CombHT

-- Rationale: the second step of CombHT's composite security proof (hybrid to the full-spec law), cut out so that each proof file stays under 1 MB.

set_option autoImplicit false

namespace OptHT

open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.SpecPi CombX.SpecW CombX.BinsLat
  CombX.CombSIn CombX.PreSub CombX.C6Mass CombX.PileLat
open OblivCircuit (uprob)
open scoped ENNReal
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins
  CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub
  CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat
  CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe
  CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG
  OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ
  CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk
  CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW
  CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
open CombX.SpecS
open CombX CombX.C6Clip

variable {w : ℕ}
variable {w : ℕ}
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  (SPl : LkX o.p.MP fP jP' HPf RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC' HCf RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP' HPf RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC' HCf RepC teC' LTC')

open Classical in
include hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe in
/-- **CombHT: the real experiment is close to the full-spec mixture.** Under the hypotheses of
`comb_real_hyb` together with the Extract-side geometry (`EOGeo`, `SrcGeo`, `EAGeo` of the source
map `ι`, `ι` injective, region sizes), the real experiment of the CombHT machine is
`(del140 + Pr[¬GLoad] + 2·del140)`-close to the mixture that draws latents `a ~ Wa` and a uniform
oracle `O` and then, on good latents (`GdL`), a uniform input permutation `π` and the full-spec
law `Sfull` (sub-table stash sets clipped to their bounds by `clipF`, Extract through `PsiR`), and on
bad latents any `Y a O`. -/
theorem comb_real_full (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (adv : OblivHT.Adversary w o.e.g.q.n) (hJ : DistinctKeys adv.input) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD)
    (hμ : o.e.g.q.μ < 2 ^ w)
    (hP0 : ∀ O X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ O ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ O X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hpbP : o.p.bP = o.e.g.q.ovA) (hpSP : o.p.SpP = o.e.g.SpP) (hpbB : o.p.bB = o.e.g.q.binA)
    (hpSB : o.p.SpB = o.e.g.q.st) (hpB : o.p.B = o.e.g.q.B) (hpbC : o.p.bC = o.e.g.bC)
    (hpSC : o.p.SpC = o.e.g.SpC)
    (hlay : o.p.bB + o.p.B * o.p.SpB ≤ o.p.bP ∧ o.p.bP + o.p.SpP ≤ o.p.bC)
    (haP : ∀ a, ∀ e ∈ LTP' a, e.2 < o.p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < o.p.SpB) (haC : ∀ c, ∀ e ∈ LTC' c, e.2 < o.p.SpC)
    (hbL : ∀ a b c, (LTP' a).length + (LTB b).length + (LTC' c).length ≤ o.p.Cl)
    (hX : o.e.g.bC + o.e.g.SpC ≤ o.e.XA + 3 * o.e.NT)
    (htP : ∀ a ∈ teP', a.2 < o.e.g.SpP) (htB : ∀ a ∈ teB, a.2 < o.e.g.q.st)
    (htC : ∀ a ∈ teC', a.2 < o.e.g.SpC)
    (hcn : teP'.length + o.e.g.q.B * teB.length + teC'.length + K330 o.e < o.e.g.C)
    (hsP : 3 * (o.e.g.q.n - o.e.g.q.nK) ≤ o.e.g.SpP)
    (hbP3 : 3 * o.e.g.q.n ≤ o.p.bB) (hl : Lay o.e (3 * o.e.g.q.n))
    (hfL : fL fP fB fC ≤ fuel) (hfE : 1 + F300 o.e ≤ fuel)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < o.e.g.q.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < o.e.g.SpP) (htb : ∀ e ∈ tb, e.2 < o.e.g.SpC)
    (hb : c1 o.e.g + 2 * (ccTC w o.e.g.q.n).cost + KRD o.e.g + tbP.length + o.e.g.q.B * TB +
      2 * (2 * o.e.g.NI) + tb.length + K200 o.e.g < o.e.g.C)
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hmP : 16 * (o.e.g.q.n - o.e.g.q.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w) (hmB : 16 * o.e.g.q.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w) (hmC : 16 * (o.e.g.q.B * m) ≤ 2 ^ jC)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hqP : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τP bP)
    (hqB : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τB bB)
    (hqC : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τC bC)
    (Y : Lat o.e.g K → Oracle w → PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)))
    (hmPe : mP = o.e.g.m) (hmCe : mC = o.e.g.m)
    (hpB' : pB = o.e.g.q.ovA + 3 * (o.e.g.q.n - o.e.g.q.nK))
    (hszP : 3 * (o.e.g.q.n - o.e.g.q.nK) + 3 * o.e.g.m ≤ o.e.g.SpP)
    (hcB : cB = o.e.g.bC + 3 * (o.e.g.q.B * m)) (hszC : 3 * (o.e.g.q.B * m) + 3 * o.e.g.m ≤ o.e.g.SpC)
    (hst : 3 * o.e.g.q.μ ≤ o.e.g.q.st) (ho : EOGeo o.e) (hn : o.e.g.q.n ≤ o.e.NT)
    (hs : ∀ a < 3 * o.e.g.q.n, o.e.srcO a = o.e.XA + a)
    (hSG : SrcGeo o.e (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m))
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hA : EAGeo o.e (sRof o.e ι))
    (hι : Function.Injective ι) :
    Close (realExpX o.e.g.m o.e.g.m (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel adv T)
      ((Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK).bind fun a =>
        (PMF.uniformOfFintype (Oracle w)).bind fun O =>
          if GdL o.e.g a then (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind
            (fun π => CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
              (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC)
              (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
                (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
                (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
              (Orun o adv hBK a O π) π)
          else Y a O)
      (del140 o.e.g sP s sC m + uprob (fun p : (Fin o.e.g.q.n → Fin o.e.g.q.B) ×
          (Fin o.e.g.q.nK → Fin o.e.g.q.B) => ¬ GLoad o.e.g.q.μ p.1 p.2) +
        (del140 o.e.g sP s sC m + del140 o.e.g sP s sC m)) := by
  sorry

end OptHT
