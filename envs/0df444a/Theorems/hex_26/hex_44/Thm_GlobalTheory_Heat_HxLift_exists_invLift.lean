-- Prove2me | Theorems.hex_26.hex_44.Thm_GlobalTheory_Heat_HxLift_exists_invLift
-- name    : GlobalTheory.Heat.HxLift.exists_invLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:41:01.907562+00:00
-- url     : https://prove2.me/theorems/2644f163-0f53-52eb-891d-41c0eefd21c2
-- title:
--   Hx Lift: exists inv Lift
-- statement:
--   The Hx Lift construction uses the exists inv Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusInvariantLiftDerivationRaynaud.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusInvariantLiftDerivationRaynaud.lean#L23-L33

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_b4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFormSec
import Definitions.hex_13.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationLiftRaynaudPreimageAffineStatement
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageProjectionAbelianPartStatement
import Definitions.hex_c1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldExtendingAffineDerivationStatement
import Definitions.hex_e9.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightPreservingLiftOfBaseDerivationStatement
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPreservingVectorFieldOnSmallerPreimagesStatement
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantLiftDerivationRaynaud
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.Heat GlobalTheory.Heat.HxLift

theorem GlobalTheory.Heat.HxLift.exists_invLift : ∀ (R : Type) [CommRing R] [IsDomain R] (Q : DegPre R) (O : Type) [CommRing O] [StarRing O] [Module O Q.X] (oa : Q.OAct O) (Y : Ray oa) (V : Q.P.A.left.affineOpens) (D : Derivation ℤ R R), ∃ d : Fld Y.H.left, IsLift Y.H ⇑D (Y.q.left ⁻¹ᵁ V.1) d ∧ ∀ (α : Q.X) (V' : Q.P.A.left.Opens), V' ≤ V.1 → ∀ f, IsWt Y α (Y.q.left ⁻¹ᵁ V') f → IsWt Y α (Y.q.left ⁻¹ᵁ V') (d _ f) := by sorry
