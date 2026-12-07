-- Prove2me | Theorems.hex_01.hex_2c.Thm_UpperTheory_Gal_crystallineComparison_affFin_of
-- name    : UpperTheory.Gal.crystallineComparison.affFin_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:35.473139+00:00
-- url     : https://prove2.me/theorems/012ce420-2980-5ceb-9660-7238fbb754b9
-- title:
--   crystalline Comparison: aff Fin of
-- statement:
--   The crystalline Comparison construction uses the aff Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PAffFin.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PAffFin.lean#L9-L15

import Mathlib
import Definitions.hex_2b.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleOfCrystalline
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Definitions.hex_d8.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PAffFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct Module Matrix
open scoped Formalism.Per
open UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.affFin_of :
    AffFinProj := by sorry
