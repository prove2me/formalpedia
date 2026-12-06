-- Prove2me | solution 1 for GlobalTheory.ULie.Before.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:24:58.60842+00:00
-- url     : https://prove2.me/submissions/3fe68060-9681-49ab-98dd-c9758042c8ed

import Mathlib
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open GlobalTheory.Orb (archMat)
open GlobalTheory GlobalTheory.ULie
namespace GlobalTheory.ULie
namespace Before
theorem _root_.solution {r : ℕ} {S : Finset (Fin r)} {n : ℕ} {p q s : Fin n} (h : Before S n p q) (h' : Before S n q s) :
    Before S n p s := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨k', -, h'⟩ := h'
  exact ⟨k, hk, by omega⟩
end Before
end GlobalTheory.ULie
