-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_form_pos__ff007ab28744
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:39:54.751087+00:00
-- url     : https://prove2.me/submissions/7b0b595b-25e1-411e-9c2d-d68d4cd7c615

import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
import Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
import Definitions.hex_4d.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTGeo
import Definitions.hex_c5.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTLat
import Theorems.hex_40.hex_91.Thm_Formalism_BasicNotions_HSpace_form_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK) (hpos : S.IsPosDef)
include hσ hsig hpos
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
theorem _root_.solution (σ : E →+* ℂ) (x : S.V) (hx : x ≠ 0) : ∃ c : ℝ, 0 < c ∧ σ (S.hT x x) = c :=
  S.form_pos hsig σ (fun a ↦ hσ σ a) (hpos σ) x hx
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
