-- Prove2me | Theorems.hex_1c.hex_0f.Thm_PositivityTheory_Rg_Cz_sd_conj_single
-- name    : PositivityTheory.Rg.Cz.sd_conj_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:12:53.228297+00:00
-- url     : https://prove2.me/theorems/1c0f34b8-1819-5833-981c-535ce25046a1
-- title:
--   Cz: sd conj single
-- statement:
--   The Cz construction uses the sd conj single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/ConjSingleApply.lean#L72-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/ConjSingleApply.lean#L72-L98

import Definitions.hex_f5.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_1b.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ConjSingleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.Rg.Cz.sd_conj_single (b : GL (Fin a) (Cinf E)) (hb : ∀ i j : Fin a, j < i → b.val i j = 0) (p q : Fin a)
    (hpq : p < q) (x : Cinf E) :
    sd (b.val * Matrix.single p q x * (b⁻¹).val) = if (p : ℕ) + 1 = q then b.val p p * x * (b⁻¹).val q q else 0 := by sorry
