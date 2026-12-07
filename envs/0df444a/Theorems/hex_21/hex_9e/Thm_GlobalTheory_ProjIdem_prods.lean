-- Prove2me | Theorems.hex_21.hex_9e.Thm_GlobalTheory_ProjIdem_prods
-- name    : GlobalTheory.ProjIdem.prods
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:42.757314+00:00
-- url     : https://prove2.me/theorems/219e5a3d-0888-545c-b87e-c610cefd0737
-- title:
--   Proj Idem: prods
-- statement:
--   The Proj Idem construction uses the prods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneOrthogonalIdempotents.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneOrthogonalIdempotents.lean#L82-L92

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_36.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneOrthogonalIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar
noncomputable section
open GlobalTheory GlobalTheory.ProjIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ProjIdem.prods (σ : E →ₐ[F] E) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E) (H : Plane E n n₁) (hσ : ∀ x, σ (σ x) = x)
    (hJ : ∀ i j, σ (J j i) = -J i j) (xx : form σ J H.x H.x = 0) (yy : form σ J H.y H.y = 0)
    (xy : form σ J H.x H.y = 1) :
    prX σ J H * prX σ J H = prX σ J H ∧ prY σ J H * prY σ J H = prY σ J H ∧
      prX σ J H * prY σ J H = 0 ∧ prY σ J H * prX σ J H = 0 := by sorry
