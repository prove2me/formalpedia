-- Prove2me | solution 1 for Formalism.L2.SG.Pf.same_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:12:38.846183+00:00
-- url     : https://prove2.me/submissions/3e084a06-f889-4acb-b1bc-2190e6e7f6bb

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_a7.hex_66.Thm_P2M_Formalism_L2_SG_Pf_p__inv_004645fa3346
import Theorems.hex_34.hex_ee.Thm_P2M_Formalism_L2_SG_Pf_p__nb_142ca1574347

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (p : Point K N) {a : ℕ} (hs : sameB p.1 N a) :
    sameB p.1 N (pσ p.1 (a + 1)) ∧ pσ p.1 (pσ p.1 (a + 1) + 1) = a := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hN := p.2.2
  have i1 : pσ p.1 (pσ p.1 (a + 1)) = a + 1 := pσ_inv p.1 (a + 1) (by omega)
  have i2 : pσ p.1 (pσ p.1 a) = a := pσ_inv p.1 a (by omega)
  have l2 : pσ p.1 a < N := by have := pσ_lt p.1 a (by omega); omega
  have e1 : pσ p.1 (pσ p.1 (a + 1) + 1) = a := by rw [h2, i2]
  refine ⟨⟨by omega, by rw [e1, i1], ?_⟩, e1⟩
  rcases pσ_nb p.1 p.2.1 (pσ p.1 (a + 1)) (by omega) with ⟨_, hh⟩ | hh
  · exact hh
  · rw [e1, i1] at hh; omega
end Formalism.L2.SG.Pf
