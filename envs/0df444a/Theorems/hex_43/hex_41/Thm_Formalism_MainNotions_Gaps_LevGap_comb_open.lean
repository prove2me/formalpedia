-- Prove2me | Theorems.hex_43.hex_41.Thm_Formalism_MainNotions_Gaps_LevGap_comb_open
-- name    : Formalism.MainNotions.Gaps.LevGap.comb_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:01:37.857074+00:00
-- url     : https://prove2.me/theorems/434123c8-f51b-5b37-be43-3d47ef2c0b5d
-- title:
--   Lev Gap: comb open
-- statement:
--   The Lev Gap construction uses the comb open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L122-L125

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R]
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] Formalism.MainNotions.Gaps.LevGap.topT
attribute [local instance] Formalism.MainNotions.Gaps.LevGap.modT
variable [FiniteDimensional F E]

theorem Formalism.MainNotions.Gaps.LevGap.comb_open {ι : Type} [Fintype ι] (e : ι → E) (he : Submodule.span F (Set.range e) = ⊤) :
    IsOpenMap (comb (F := F) R e) := by sorry
