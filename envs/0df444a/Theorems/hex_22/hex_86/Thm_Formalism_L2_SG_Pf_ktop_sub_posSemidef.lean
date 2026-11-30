-- Prove2me | Theorems.hex_22.hex_86.Thm_Formalism_L2_SG_Pf_ktop_sub_posSemidef
-- name    : Formalism.L2.SG.Pf.ktop_sub_posSemidef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:02:49.963474+00:00
-- url     : https://prove2.me/theorems/2286d0d2-6c3a-4a28-a9ab-c851c773164f
-- title:
--   Pf: ktop sub pos Semidef
-- statement:
--   The Pf construction uses the ktop sub pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L533-L595
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L533-L595

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SupportG
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.ktop_sub_posSemidef {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p, (D.s.atP p).Fp}
    {T T' : ℕ} {ι : Type*} [Fintype ι] (w : ι → Point D.host.E (D.R.rS + 1)) (θ0 : ∀ p, Option ((M p).Cls D.R.rS))
    (Sx : ι → Finset (PlF D)) (hU : ∀ x, UnramOff M δ T T' θ0 (Sx x) (w x)) (hB : ∀ x p, BBsq M δ T T' p (w x))
    (Θs : Finset (Option D.host.E × (∀ p, Option ((M p).Cls D.R.rS))))
    (hΘ : ∀ j ∈ Θs, (∃ x, j.1 = kind (w x)) ∧ Restricted θ0 j.2) :
    (Matrix.of fun x y => KtopG M δ T T' (w x) (w y) - ∑ j ∈ Θs, (((autR M j.2)⁻¹ : ℝ) : ℂ) *
      BBG M δ T T' (w x) j.1 j.2 * star (BBG M δ T T' (w y) j.1 j.2)).PosSemidef := by sorry
