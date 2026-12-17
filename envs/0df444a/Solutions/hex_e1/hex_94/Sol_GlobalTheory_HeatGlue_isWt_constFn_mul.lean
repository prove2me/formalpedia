-- Prove2me | solution 1 for GlobalTheory.HeatGlue.isWt_constFn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:02:31.776357+00:00
-- url     : https://prove2.me/submissions/c81b5253-7a1a-478e-a8cf-c3c75570b09c

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_3c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldConstFnEqZeroStatement
import Definitions.hex_e9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldPreservesRaynaudTorusWeightStatement
import Definitions.hex_db.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusWeightScalarZeroCharacterEqOneStatement
import Definitions.hex_b8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelat
import Theorems.hex_73.hex_ba.Thm_GlobalTheory_HeatGlue_valR_constFn
import Theorems.hex_24.hex_e3.Thm_GlobalTheory_HeatGlue_valR_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_da.hex_8c.Thm_GlobalTheory_ArcPts_SecValue_valR_constFn
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeatGlue
open GlobalTheory.KS
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X]
  {oa : Q.OAct O} (Y : Ray oa)
variable {Y}
namespace GlobalTheory.HeatGlue
theorem _root_.solution {α : Q.X} {W : Y.H.left.Opens} {f : Γ(Y.H.left, W)} (hf : IsWt Y α W f) (r : R) :
    IsWt Y α W (constFn Y.H.hom W r * f) := by
  intro S _ φ x x' c a a' ha ha' h1 h2 hq hc
  have e : ∀ (z : Over.mk (spMap φ) ⟶ Y.H) (b : Sp S ⟶ Y.H.left), b = z.left → ⊤ ≤ b ⁻¹ᵁ W →
      valR b W (constFn Y.H.hom W r) = φ r := fun z b hb hW => by
    subst hb; exact valR_constFn z.left Y.H.hom φ (Over.w z) hW r
  rw [valR_mul a' h2, valR_mul a h1, e x' a' ha' h2, e x a ha h1, hf S φ x x' c a a' ha ha' h1 h2 hq hc]
  ring
end GlobalTheory.HeatGlue
