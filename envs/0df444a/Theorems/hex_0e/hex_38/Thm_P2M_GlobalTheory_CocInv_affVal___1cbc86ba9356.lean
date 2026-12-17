-- Prove2me | Theorems.hex_0e.hex_38.Thm_P2M_GlobalTheory_CocInv_affVal___1cbc86ba9356
-- name    : P2M_GlobalTheory_CocInv_affVal___1cbc86ba9356
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:08:35.241216+00:00
-- url     : https://prove2.me/theorems/0e38e17a-693a-5b10-9c4c-1cda9352b500
-- title:
--   P2 M Global Theory Coc Inv aff Val   1cbc86ba9356: P2 M Global Theory Coc Inv aff Val   1cbc86ba9356
-- statement:
--   The P2 M Global Theory Coc Inv aff Val   1cbc86ba9356 construction uses the P2 M Global Theory Coc Inv aff Val   1cbc86ba9356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundarySndTr.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundarySndTr.lean#L24-L26

import Mathlib
import Definitions.hex_12.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobouStatement
import Definitions.hex_57.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfNaturalOnAlgebraPointsOfCoverStatement
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundarySndTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CocInv
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]

theorem P2M_GlobalTheory_CocInv_affVal___1cbc86ba9356 (V : A.left.affineOpens) (P : GPt A) (h : P.In V.1) (f : CechDR.Sec (A.hom ≫ 𝟙 (Sp K)) V.1) :
    (affVal V P h).ρ f = valR P.x V.1 f := by sorry

alias «GlobalTheory».«CocInv».«affVal_ρ» := P2M_GlobalTheory_CocInv_affVal___1cbc86ba9356
