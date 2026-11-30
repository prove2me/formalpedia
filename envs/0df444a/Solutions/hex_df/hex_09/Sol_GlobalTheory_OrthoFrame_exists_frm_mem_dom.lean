-- Prove2me | solution 1 for GlobalTheory.OrthoFrame.exists_frm_mem_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:29:00.72464+00:00
-- url     : https://prove2.me/submissions/abcb5026-16ac-4e14-9aad-711fb79a3300

import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_48.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImEmbHermSelf
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_ab.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankT
import Definitions.hex_46.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameMemFlagDomain
import Theorems.hex_c4.hex_54.Thm_GlobalTheory_OrthoFrame_exists_approx_cmType
import Theorems.hex_24.hex_59.Thm_GlobalTheory_OrthoFrame_dom_nonempty
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.OrthoFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.OrthoFrame
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r),
    ∃ u : Fin r → Fin r → E, GlobalTheory.OrthoFrame.frm X.Ψ u ∈ X.dom := by
  intro E _ _ _ r X
  obtain ⟨P, hP⟩ := dom_nonempty X
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (FourierCoefficientDomain.isOpen_dom X) P hP
  choose u hu using fun a k : Fin r =>
    exists_approx_cmType X.Ψ X.cmType (fun τ => P τ k a) hε
  refine ⟨u, hb ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_pi_lt_iff hε]
  intro τ
  rw [dist_pi_lt_iff hε]
  intro k
  rw [dist_pi_lt_iff hε]
  intro a
  exact hu a k τ
end GlobalTheory.OrthoFrame
