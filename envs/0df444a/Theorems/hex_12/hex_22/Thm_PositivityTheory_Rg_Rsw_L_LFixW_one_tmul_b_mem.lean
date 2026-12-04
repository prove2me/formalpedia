-- Prove2me | Theorems.hex_12.hex_22.Thm_PositivityTheory_Rg_Rsw_L_LFixW_one_tmul_b_mem
-- name    : PositivityTheory.Rg.Rsw.L.LFixW.one_tmul_b_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:26:26.634486+00:00
-- url     : https://prove2.me/theorems/1222a0d2-634e-5d88-8ced-72e0162fff5e
-- title:
--   LFix W: one tmul b mem
-- statement:
--   The LFix W construction uses the one tmul b mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixWB.lean#L92-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixWB.lean#L92-L104

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_79.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU Filter
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E]
variable {v : HeightOneSpectrum (𝓞 F)}

theorem PositivityTheory.Rg.Rsw.L.LFixW.one_tmul_b_mem (hv : IsGood F E v) (k : Fin (Module.finrank F E)) :
    (1 : Fv F v) ⊗ₜ[F] bE F E k ∈ intLoc F E v := by sorry
