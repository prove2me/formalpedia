-- Prove2me | Theorems.hex_3c.hex_47.Thm_GlobalTheory_InvFieldBase_real_part
-- name    : GlobalTheory.InvFieldBase.real_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:18:42.670744+00:00
-- url     : https://prove2.me/theorems/3c47e2a6-e6c9-5987-a26a-aed0cc09bc16
-- title:
--   Inv Field Base: real part
-- statement:
--   The Inv Field Base construction uses the real part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantVectorFieldOfTangentVectorOrigin.lean#L207-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantVectorFieldOfTangentVectorOrigin.lean#L207-L233

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_73.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualNumberThickeningOpenDecompStatement
import Definitions.hex_b6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantVectorFieldOfTangentVectorOrigin
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_ad.hex_40.Thm_GlobalTheory_KS_DlogPol_preimage_transl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
noncomputable section
open GlobalTheory GlobalTheory.InvFieldBase
variable {R : Type} [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (v : TanM (𝟙 (Sp R)) G)

theorem GlobalTheory.InvFieldBase.real_part (O : G.left.Opens) (f a b : Γ(G.left, O))
    (h : ((transl G v).left.appLE O _ (preimage_transl G v O).ge).hom f =
      ((snd (tEpsG (𝟙 (Sp R))) G).left.app O).hom a + constFn (fst (tEpsG (𝟙 (Sp R))) G).left _ DualNumber.eps *
        ((snd (tEpsG (𝟙 (Sp R))) G).left.app O).hom b) : a = f := by sorry
