-- Prove2me | Theorems.hex_00.hex_34.Thm_GlobalTheory_DefiniteStab_basis_smul_mem
-- name    : GlobalTheory.DefiniteStab.basis_smul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:54:07.483905+00:00
-- url     : https://prove2.me/theorems/00345e1b-a5c9-5505-8934-0b84d949eaf1
-- title:
--   Definite Stab: basis smul mem
-- statement:
--   The Definite Stab construction uses the basis smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenStabOfDefinite.lean#L182-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenStabOfDefinite.lean#L182-L192

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cont
open GlobalTheory GlobalTheory.DefiniteStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DefiniteStab.basis_smul_mem {n : ℕ} {X : Spc F E n} {t : E} (ht : ∀ k, ∃ o : 𝓞 E, t * Module.finBasis F E k = o)
    {u : AE F E} (hu : ∀ k, (basA F E).repr u k ∈ intFin F) {z : Fin n → AE F E} (hz : z ∈ latHat X) :
    (inclR (F := F) (AF F) t * u) • z ∈ latHat X := by sorry
