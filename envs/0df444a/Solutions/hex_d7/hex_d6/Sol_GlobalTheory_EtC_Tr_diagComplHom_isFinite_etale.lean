-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.diagComplHom_isFinite_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:27:35.140663+00:00
-- url     : https://prove2.me/submissions/0f156d8c-f9d0-45e5-8c89-eddcd8340ff5

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_79.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagonalComplementSecondProjectionIsFiniteEtale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
namespace GlobalTheory.EtC.Tr
theorem _root_.solution : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f],
    IsFinite (GlobalTheory.EtC.Tr.diagComplHom f) ∧ Etale (GlobalTheory.EtC.Tr.diagComplHom f) := by
  intro Z X f _ _
  have hopen : IsOpen (Set.range (pullback.diagonal f)) :=
    (pullback.diagonal f).isOpenEmbedding.isOpen_range
  have hcl : IsClosedImmersion (diagCompl f).ι :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι]
      exact hopen.isClosed_compl)
  unfold diagComplHom
  exact ⟨inferInstance, inferInstance⟩
end GlobalTheory.EtC.Tr
