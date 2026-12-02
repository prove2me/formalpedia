-- Prove2me | Theorems.hex_00.hex_e9.Thm_LateralTheory_EtaleFoundations_CongruenceLocalDecomposition_indEt_trans
-- name    : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.indEt_trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:38:39.666487+00:00
-- url     : https://prove2.me/theorems/00e9a4a6-2eff-5e74-afd7-15480e37a718
-- title:
--   Congruence Local Decomposition: ind Et trans
-- statement:
--   The Congruence Local Decomposition construction uses the ind Et trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/StrictHenselianAcyclic.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/StrictHenselianAcyclic.lean#L21-L30

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6a.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCThree
import Definitions.hex_4d.hex_28.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCTwo
import Definitions.hex_c8.hex_9e.Def_Development_EtaleCohomology_TateTwists_FinitaryBaseChangeInjective
import Definitions.hex_5b.hex_d2.Def_Development_EtaleCohomology_TateTwists_FinitaryFilteredColimit
import Definitions.hex_a5.hex_98.Def_Development_EtaleCohomology_TateTwists_FinitaryLowerBound
import Definitions.hex_d2.hex_a5.Def_Development_EtaleCohomology_TateTwists_StrictHenselianEtaleSection
import Definitions.hex_ac.hex_86.Def_Development_EtaleCohomology_TateTwists_EtaleChapterAFive
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.CongruenceLocalDecomposition

theorem LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.indEt_trans (R B A : Type) [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra B A] [Algebra R A]
    [IsScalarTower R B A] [Algebra.Etale R B] (h : IndEt B A) : IndEt R A := by sorry
