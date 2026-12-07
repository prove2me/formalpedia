-- Prove2me | Theorems.hex_23.hex_56.Thm_GlobalTheory_StabLine_mat_extH_eq
-- name    : GlobalTheory.StabLine.mat_extH_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:32.363804+00:00
-- url     : https://prove2.me/theorems/23561a35-9bf4-5cb2-b0f5-ecb8b522b36f
-- title:
--   Stab Line: mat ext H eq
-- statement:
--   The Stab Line construction uses the mat ext H eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanOrbitExpEigenvector.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanOrbitExpEigenvector.lean#L53-L62

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
import Definitions.hex_e8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanOrbitExpEigenvector
import Theorems.hex_9e.hex_b5.Thm_GlobalTheory_AutFunCompare_mat_extH
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU tensNU_tmul extH)
open GlobalTheory.AutFunCompare (sgW sgW_mul mat_extH)
noncomputable section
open GlobalTheory GlobalTheory.StabLine

theorem GlobalTheory.StabLine.mat_extH_eq {F E R R' : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R]
    [CommRing R'] [Algebra F R'] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (j : R →ₗ[F] R') (hj : ∀ a b, j (a * b) = j a * j b) (g : HA R σ J) (r s : Fin n) :
    (HA.mat R' σ J (extH σ J j hj g)).1 r s =
      (1 : Matrix (Fin n) (Fin n) (R' ⊗[F] E)) r s +
        tensNU j hj ((HA.mat R σ J g).1 r s - (1 : Matrix (Fin n) (Fin n) (R ⊗[F] E)) r s) := by sorry
