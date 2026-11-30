-- Prove2me | Theorems.hex_32.hex_05.Thm_Formalism_L2_Pj_chi_eq_one_of_read
-- name    : Formalism.L2.Pj.chi_eq_one_of_read
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:29:38.51361+00:00
-- url     : https://prove2.me/theorems/3205e4e3-78c9-5be9-bf2f-69ca73d94b44
-- title:
--   Pj: chi eq one of read
-- statement:
--   The Pj construction uses the chi eq one of read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L75-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L75-L83

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable (U : Unf Xo c σ r)

theorem Formalism.L2.Pj.chi_eq_one_of_read (hU : IsUnf U) (hR : RdInvG U) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hdn : Dom a n)
    {f : Rul Xo c} (hf : f ∈ sec Xo c a n) {k : U.Comp} {γ : GL (Fin r) E} (hγ : γ ∈ (U.X k).Γ)
    {x : Frame (U.X k).Ψ r} (hx : x ∈ (U.X k).dom) (h0 : rdU U f k x ≠ 0) :
    (U.X k).χ (laU U a n k) γ = 1 := by sorry
