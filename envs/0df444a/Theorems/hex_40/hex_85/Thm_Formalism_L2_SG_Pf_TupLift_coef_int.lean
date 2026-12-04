-- Prove2me | Theorems.hex_40.hex_85.Thm_Formalism_L2_SG_Pf_TupLift_coef_int
-- name    : Formalism.L2.SG.Pf.TupLift.coef_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:01:46.291693+00:00
-- url     : https://prove2.me/theorems/4085284e-ab7b-5b62-a13a-a5862d5f100d
-- title:
--   Tup Lift: coef int
-- statement:
--   The Tup Lift construction uses the coef int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupLift.lean#L55-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupLift.lean#L55-L73

import Mathlib
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Definitions.hex_41.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupGlob
import Definitions.hex_94.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_DiffIdealNeBot
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupLift
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Pf.TupOrb
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.TupLift.coef_int {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {T' : E} {F₁ : LFlag S r T'} (hT : T' ≠ 0)
    (hL : IsLift Λ F₁) (hC : IsFixedConv Λ g F₁) {m : S.V ≃ₗ[E] S.V} (hm : m ∈ NLam Λ F₁)
    {U : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (hU : ∀ b, m (frame F₁ b) = ∑ c, U c b • frame F₁ c)
    (P : HeightOneSpectrum (𝓞 E)) (hg : (g : 𝓞 E) ∈ P.asIdeal) (b : Fin (r + 1)) :
    ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∀ c, ∃ o : 𝓞 E, (s : E) * U c b = (o : E) := by sorry
