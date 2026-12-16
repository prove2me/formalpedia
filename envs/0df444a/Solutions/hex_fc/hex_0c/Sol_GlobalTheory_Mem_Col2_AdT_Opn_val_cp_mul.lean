-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.Opn.val_cp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:10:32.521313+00:00
-- url     : https://prove2.me/submissions/6c3a7285-07c2-4353-93bd-9625cf89730f

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfComponentZeroUnderPrime
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.Opn
open scoped TensorProduct
open Filter Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
attribute [local instance] Algebra.TensorProduct.rightAlgebra rlt_top rlt_isModTop rlt_topRing
namespace GlobalTheory.Mem.Col2.AdT.Opn
theorem _root_.solution {ι : 𝒜 ≃+* FiniteAdeleRing (𝓞 E) E} (hι : GlobalTheory.TwU.IsAdIso ι) (Q : HeightOneSpectrum (𝓞 E)) (c : E) (x : 𝒜) :
    Valued.v (ι (iA F E c⁻¹ * x) Q) ≤ 1 ↔ Valued.v (cp ι Q x) * (Q.valuation E c)⁻¹ ≤ 1 := by
  have e : cp ι Q (iA F E c⁻¹) = ((c⁻¹ : E) : Q.adicCompletion E) := by
    show ι (c⁻¹ ⊗ₜ[F] 1) Q = _
    rw [hι.1]
    rfl
  show Valued.v (cp ι Q (iA F E c⁻¹ * x)) ≤ 1 ↔ _
  rw [map_mul, map_mul, e, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', map_inv₀, mul_comm]
end GlobalTheory.Mem.Col2.AdT.Opn
