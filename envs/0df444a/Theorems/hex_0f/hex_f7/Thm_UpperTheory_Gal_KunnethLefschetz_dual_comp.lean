-- Prove2me | Theorems.hex_0f.hex_f7.Thm_UpperTheory_Gal_KunnethLefschetz_dual_comp
-- name    : UpperTheory.Gal.KunnethLefschetz.dual_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:38:26.41625+00:00
-- url     : https://prove2.me/theorems/0ff715e1-798a-52d7-93a4-607dfb706f05
-- title:
--   Kunneth Lefschetz: dual comp
-- statement:
--   The Kunneth Lefschetz construction uses the dual comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/AdicTopOf.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/AdicTopOf.lean#L71-L87

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct DirectSum
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
variable (h1 : ProjBC) (h2 : SumCl) (h5 : SumHl) (h6 : PiBC) (hQ : QDual) (hS : InSum)
  {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
include h1 h2 hQ

theorem UpperTheory.Gal.KunnethLefschetz.dual_comp (M : Model l K) (hM : M.Good) (d : ℕ) (hc : M.Conn d) {r : ℕ} {Y : Fin r → Scheme.{0}}
    (j : ∀ s, Y s ⟶ GlobalTheory.Et.geom (PadicAlgCl l) M.q) (hj : IsSum j) (hY : ∀ s, IsIntegral (Y s)) (s : Fin r) : Dual l d (Y s) := by sorry
