-- Prove2me | Theorems.hex_3c.hex_39.Thm_GlobalTheory_ThetaLie_mem_span_of_sum_eq
-- name    : GlobalTheory.ThetaLie.mem_span_of_sum_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:16:06.258593+00:00
-- url     : https://prove2.me/theorems/3c39e24d-0f08-5540-9636-dbd95a964ea8
-- title:
--   Theta Lie: mem span of sum eq
-- statement:
--   The Theta Lie construction uses the mem span of sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleFiniteMapsForallPlaces.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleFiniteMapsForallPlaces.lean#L16-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_8e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleFiniteMapsForallPlaces
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThetaLie
open GlobalTheory.RealLift GlobalTheory.RealLift.Main Formalism.BasicNotions.TH GlobalTheory.FockAlg
open scoped Classical

theorem GlobalTheory.ThetaLie.mem_span_of_sum_eq {X Y : Type} {m k : ℕ} (u : Fin m → X → ℂ) (hu : LinearIndependent ℂ u)
    (G : Fin m → Y → ℂ) (h : Fin k → X → ℂ) (g : Fin k → Y → ℂ) (π : Y → X)
    (hsplit : ∀ x y, ∃ y', π y' = x ∧ (∀ l, G l y' = G l y) ∧ ∀ j, g j y' = g j y)
    (hsum : ∀ y, ∑ l, u l (π y) * G l y = ∑ j, h j (π y) * g j y) (l : Fin m) :
    G l ∈ Submodule.span ℂ (Set.range g) := by sorry
