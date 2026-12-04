-- Prove2me | Theorems.hex_2f.hex_f3.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nf_pointwise
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.nf_pointwise
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:34:14.735153+00:00
-- url     : https://prove2.me/theorems/2ff37e3a-ffe8-4d1e-9533-a2cf6fd88f7a
-- title:
--   Normal Form Relations: nf pointwise
-- statement:
--   The Normal Form Relations construction uses the nf pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L384-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L384-L424

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.nf_pointwise (hTT : 0 ≤ P.TT) (hM : MA.IsModelLevel P (MA.DQ P) L)
    (hfn : ∀ b ∈ BB P L, ∀ f ∈ L.fns, Commute b f) {x : MA.A P (MA.DQ P)} {n : ℕ}
    (hx : x ∈ NFs L (BB P L) (L.Di ^ n) n) (s : ℕ) :
    ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (u : Fin m → List (MA.A P (MA.DQ P))),
      (∀ j, b j ∈ Submonoid.closure (MA.bddSet P L)) ∧ (∀ j, (u j).length = n ∧ ∀ a ∈ u j, a ∈ MA.hatSet P L) ∧
      ∀ f g : M.Ty P → MA.SmQ P.r P.TT,
        (∀ ρ q, MA.evQ P (g ρ) q = ((MA.Gq P q ^ s : ℝ) : ℂ) * MA.evQ P (f ρ) q) → ∀ (q : MA.Qp P.r P.TT) ρ,
        MA.evQ P (MA.actA P x g ρ) q = ((MA.Gq P q ^ s : ℝ) : ℂ) * ((∏ l, q.1.1 l) * q.1.2)⁻¹ ^ n *
          ∑ j, MA.evQ P (MA.actA P (b j * (u j).prod) f ρ) q := by sorry
