-- Prove2me | Theorems.hex_01.hex_f2.Thm_P2M_GlobalTheory_GroupBplus_Aff_Glue_torsMap_id__a505a00a33a2
-- name    : P2M_GlobalTheory_GroupBplus_Aff_Glue_torsMap_id__a505a00a33a2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:57:33.444081+00:00
-- url     : https://prove2.me/theorems/01f2042b-735c-5499-897e-229fb0a9cf29
-- title:
--   P2 M Global Theory Group Bplus Aff Glue tors Map id  a505a00a33a2: P2 M Global Theory Group Bplus Aff Glue tors Map id  a505a00a33a2
-- statement:
--   The P2 M Global Theory Group Bplus Aff Glue tors Map id  a505a00a33a2 construction uses the P2 M Global Theory Group Bplus Aff Glue tors Map id  a505a00a33a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFunctionsGlue.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFunctionsGlue.lean#L28-L32

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_05.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeAffineOpenStatement
import Definitions.hex_f6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLocalCoveringStatement
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingFromLocalizationsAwayStatement
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledMaximalCompactProductStatement
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgHomLocalizationAwayVanishStatement
import Definitions.hex_c0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFunctionsGlue
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.Glue

theorem P2M_GlobalTheory_GroupBplus_Aff_Glue_torsMap_id__a505a00a33a2 {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}
    {B : Type} [CommRing B] [Algebra R B] (z : Tors G N B) : torsMap (AlgHom.id R B) z = z := by sorry

alias «GlobalTheory».«GroupBplus».«Aff».«Glue».«torsMap_id'» := P2M_GlobalTheory_GroupBplus_Aff_Glue_torsMap_id__a505a00a33a2
