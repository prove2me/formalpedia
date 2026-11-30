-- Prove2me | Theorems.hex_43.hex_11.Thm_PositivityTheory_Rg_Cz_Coch_om_swap
-- name    : PositivityTheory.Rg.Cz.Coch.om_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:38:33.248293+00:00
-- url     : https://prove2.me/theorems/43116696-88e8-5250-9ef9-2594000e42e0
-- title:
--   Coch: om swap
-- statement:
--   The Coch construction uses the om swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CochainExpansions/EtaExpand.lean#L50-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CochainExpansions/EtaExpand.lean#L50-L71

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_6a.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CochainExpansions_SumSumProd
import Definitions.hex_97.hex_ff.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CochainExpansions_EtaExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.Coch
open PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] {q N : ℕ}

theorem PositivityTheory.Rg.Cz.Coch.om_swap (tl : Fin N → (E →+* ℂ)) (η : TV a M (Fin q ⊕ (Fin N ⊕ Fin N))) (p p' : Fin q)
    (h : pm (Equiv.swap (Sum.inl p) (Sum.inl p')) η = -η) (X : Fin N → Herm E a) :
    pm (Equiv.swap p p') (om tl η X) = -om tl η X := by sorry
