-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrVol.BR_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:40:18.424542+00:00
-- url     : https://prove2.me/submissions/41722202-f6b6-4389-ad81-68dad6b5a648

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_c3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelfDualVol
import Definitions.hex_04.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramified
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_CompanionTheory_GunrVol_mem_lat_iff
import Theorems.hex_6b.hex_e3.Thm_GlobalTheory_CompanionTheory_GunrVol_hR_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrVol
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct
open PositivityTheory.SiegelWeilFormula.Gunr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M n d : ℕ} {J : Matrix (Fin M) (Fin M) E} {T : Matrix (Fin n) (Fin n) E}
  {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {ψv : Fv F v → ℂ}
  {S : Subring (Fv F v ⊗[F] E)} {σS : S →+* S} {ϖ : Fv F v} {ε : ℤ}
namespace GlobalTheory.CompanionTheory.GunrVol
theorem _root_.solution (hG : GoodLoc σ J T bs v ψv S σS ϖ ε) {X Y : Fin n → Fin M → Fv F v ⊗[F] E}
    (hX : X ∈ latV (M := M) (n := n) bs v) (hY : Y ∈ latV (M := M) (n := n) bs v) :
    BR (Fv F v) σ J X Y ∈ v.adicCompletionIntegers F := by
  have hX' := (mem_lat_iff hG X).1 hX
  have hY' := (mem_lat_iff hG Y).1 hY
  exact sum_mem fun a _ => hG.trace_mem (hR_mem hG (hX' a) (hY' a))
end GlobalTheory.CompanionTheory.GunrVol
