-- Prove2me | solution 2 for PositivityTheory.Pf1.CLGD.Bridge.chain_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:56:55.695506+00:00
-- url     : https://prove2.me/submissions/a2a31bd9-1d14-476c-9129-71e95d1f300c

import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_f5.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_Bridge
import Theorems.hex_f1.hex_96.Thm_PositivityTheory_Pf1_CLGD_Bridge_normal_subgroupOf
import Theorems.hex_37.hex_78.Thm_PositivityTheory_Pf1_CLGD_Bridge_exists_mid
import Theorems.hex_5a.hex_41.Thm_PositivityTheory_Pf1_CLGD_Bridge_smoothSub_mono
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Topology commutatorElement
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.Bridge
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
omit [IsAlgClosure E Ω]
namespace PositivityTheory.Pf1.CLGD.Bridge
theorem _root_.solution (n : ℕ) : ∀ U V : Subgroup (Weil h), K.Chain h V → U ≤ V → ⁅V, V⁆ ≤ U →
    U.relIndex V = n → n ≠ 0 → K.SmoothSub U → K.Chain h U := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U V hV hUV hc hn hn0 hs
  rcases eq_or_ne n 1 with rfl | hn1
  · rwa [le_antisymm hUV (Subgroup.relIndex_eq_one.mp hn)]
  · have hp : n.minFac.Prime := Nat.minFac_prime hn1
    obtain ⟨W, hUW, hWV, hUWp, hWVn⟩ :=
      exists_mid hUV hc (hn ▸ hn0) hp (hn ▸ Nat.minFac_dvd n)
    have hlt : W.relIndex V < n := by
      rw [← hn] at hn0 ⊢
      rw [← hWVn]
      have hpos : 0 < W.relIndex V := by
        rcases Nat.eq_zero_or_pos (W.relIndex V) with h0 | h0
        · rw [h0, zero_mul] at hWVn; exact absurd hWVn.symm hn0
        · exact h0
      have := hp.two_le
      nlinarith
    have hW : K.Chain h W := ih _ hlt W V hV hWV (hc.trans hUW) rfl
      (by intro h0; rw [h0, zero_mul] at hWVn; exact (hn ▸ hn0) hWVn.symm) (smoothSub_mono hs hUW)
    exact K.Chain.step hW hUW (normal_subgroupOf hUW hWV hc) (hUWp ▸ hp) hs
end PositivityTheory.Pf1.CLGD.Bridge
