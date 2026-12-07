-- Prove2me | Theorems.hex_35.hex_f9.Thm_GlobalTheory_T_darboux_coordinates_doubled_space
-- name    : GlobalTheory.T.darboux_coordinates_doubled_space
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:55:18.539361+00:00
-- url     : https://prove2.me/theorems/35f95902-686b-5b35-ac75-92182f11488e
-- title:
--   T: darboux coordinates doubled space
-- statement:
--   The T construction uses the darboux coordinates doubled space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesDoubledSpaceStatement.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordinatesDoubledSpaceStatement.lean#L13-L24

import Mathlib
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDoubledSpace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDoubledSpaceStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.darboux_coordinates_doubled_space : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n m : ℕ)
    (J : Matrix (Fin m) (Fin m) E) (J' : Matrix (Fin n) (Fin n) E) (J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E),
    J₂ = dblGram finSumFinEquiv J' →
    ∀ d : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J) (incM F J')) (Fin m × Fin n),
      (∀ x : Matrix (Fin m) (Fin n) E, ∃ y z : Fin m × Fin n → F,
        d.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) →
    ∃ co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J) (incM F J₂)) (Fin m × Fin (n + n)),
      (∀ x : Matrix (Fin m) (Fin (n + n)) E, ∃ y z : Fin m × Fin (n + n) → F,
        co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) ∧
      (∀ u, (∀ i, u i ∈ diagSub (AE F E) finSumFinEquiv) → (co.e u).1 = 0) ∧
      (∀ u, (∀ i, u i ∈ antiSub (AE F E) finSumFinEquiv) → (co.e u).2 = 0) := by sorry
