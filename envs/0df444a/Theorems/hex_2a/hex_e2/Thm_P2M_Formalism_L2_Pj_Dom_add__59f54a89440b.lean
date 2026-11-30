-- Prove2me | Theorems.hex_2a.hex_e2.Thm_P2M_Formalism_L2_Pj_Dom_add__59f54a89440b
-- name    : P2M_Formalism_L2_Pj_Dom_add__59f54a89440b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:56:27.079605+00:00
-- url     : https://prove2.me/theorems/2ae20474-920e-5733-a3a1-3e48e5e942cf
-- title:
--   P2 M Formalism L2 Pj Dom add  59f54a89440b: P2 M Formalism L2 Pj Dom add  59f54a89440b
-- statement:
--   The P2 M Formalism L2 Pj Dom add  59f54a89440b construction uses the P2 M Formalism L2 Pj Dom add  59f54a89440b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L67-L68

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

theorem P2M_Formalism_L2_Pj_Dom_add__59f54a89440b {a b : (E →+* ℂ) × ℕ → ℕ} {n m : ℕ} (ha : Dom a n) (hb : Dom b m) : Dom (a + b) (n + m) := by sorry

alias «Formalism».«L2».«Pj».«Dom».«add'» := P2M_Formalism_L2_Pj_Dom_add__59f54a89440b
