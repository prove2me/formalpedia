-- Prove2me | Theorems.hex_0b.hex_45.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_gl_cancel_left__76757a3428bc
-- name    : P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_gl_cancel_left__76757a3428bc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:25:01.213534+00:00
-- url     : https://prove2.me/theorems/0b458cf6-1d91-4c16-9eb5-56eb649dcfac
-- title:
--   P2 M Formalism Indef R Fin Level Group Lemmas Lat gl cancel left  76757a3428bc: P2 M Formalism Indef R Fin Level Group Lemmas Lat gl cancel left  76757a3428bc
-- statement:
--   The P2 M Formalism Indef R Fin Level Group Lemmas Lat gl cancel left  76757a3428bc construction uses the P2 M Formalism Indef R Fin Level Group Lemmas Lat gl cancel left  76757a3428bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L164-L166

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_gl_cancel_left__76757a3428bc {R : Type} [CommRing R] {n m : ℕ} (A : GL (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    (((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) * ((A : Matrix (Fin n) (Fin n) R) * X) = X := by sorry

alias «Formalism».«IndefR».«Fin».«LevelGroupLemmas».«Lat».«gl_cancel_left'» := P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_gl_cancel_left__76757a3428bc
