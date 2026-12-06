-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.ePin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:46:57.183575+00:00
-- url     : https://prove2.me/submissions/148357b4-ef6b-4d56-a733-413b48165d58

import Definitions.hex_55.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AbsInvOf
import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_EtaleMapFirstChern
import Definitions.hex_f5.hex_af.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EPin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (G : Model l K → Prop) (Amp : ∀ M : Model l K, E.LineData M.X → Prop) (e : E.EtFam l K), e.Good → ∃ e' : EMap G (dat Amp), ∀ (M : Model l K) (a : (dat Amp).Ch M) (j : ℕ) (v : M.T j) (n : ℕ), (show (M.MS j).lim from e'.e a j v).1 n = e M n j (v.lev n) := by
  intro l _ K G Amp e he
  refine ⟨{
    e := fun {M} _ j => GlueE.eMap e he.red M j
    lin := fun {M} _ _ j z v => GlueE.eMap_lin e he.red M j (per l K).z z v
    act := fun {M} _ _ j _ v => GlueE.eMap_act e he.red he.equi M j _ v
    phi := fun {M} _ _ j v => GlueE.eMap_phi e he.red he.phi M j v
    nat := fun {_ _ u hu _ _} _ _ _ j v => GlueE.eMap_nat e he.red he.nat u hu j v
    cup := fun {M} _ _ _ _ x y z h => GlueE.eMap_cup e he.red he.cup M x y z h
    one := fun {M} _ _ => GlueE.eMap_one e he.red he.one M
    c1 := fun {M} a _ => GlueE.etale_map_first_chern e he.red he.c1 M a.1 (per l K).t rfl }, ?_⟩
  intro M a j v n
  rfl
end UpperTheory.Ru.crystallineComparison
