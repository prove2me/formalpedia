-- Prove2me | Theorems.hex_20.hex_7a.Thm_GlobalTheory_LiftLevel_mem_level_iff
-- name    : GlobalTheory.LiftLevel.mem_level_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:58:08.624593+00:00
-- url     : https://prove2.me/theorems/207ab9b1-aa0f-5353-a6c0-988f8e7548e5
-- title:
--   Lift Level: mem level iff
-- statement:
--   The Lift Level construction uses the mem level iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCharacterEmbeddingCompat.lean#L217-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCharacterEmbeddingCompat.lean#L217-L248

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftLevel
variable {D : D7}
set_option maxHeartbeats 800000

theorem GlobalTheory.LiftLevel.mem_level_iff {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (h : IsSDFrame V β Λ 1)
    {Kf : Subgroup (GA D V)} {N M : ℕ} {I J : Ideal (𝓞 D.host.E)} (hK : IsLevelK V N Kf) (hH : KfHalf V Kf M J)
    (hI : Squarefree I) (hIJ : I * J = Ideal.span {(M : 𝓞 D.host.E)}) (hN : (N : 𝓞 D.host.E) ∈ I) (k : GA D V) :
    (k ∈ GfC V ∧ Lev.finE V k ∈ St β ∧ ∀ PP : Pl D.host.E, I ≤ PP.asIdeal → redFn β PP (Lev.finE V k) = 1) ↔
      k ∈ Kf := by sorry
