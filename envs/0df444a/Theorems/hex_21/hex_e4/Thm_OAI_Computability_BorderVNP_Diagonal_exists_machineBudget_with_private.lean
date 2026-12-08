-- Prove2me | Theorems.hex_21.hex_e4.Thm_OAI_Computability_BorderVNP_Diagonal_exists_machineBudget_with_private
-- name    : OAI.Computability.BorderVNP.Diagonal.exists_machineBudget_with_private
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:01:47.546035+00:00
-- url     : https://prove2.me/theorems/21e44612-648b-5ed2-acf4-82e67977eaa7
-- title:
--   A common team-size exponent for field processors and private cell computations
-- statement:
--   Let $0<\alpha<1/1000$ and $0<\tau<\alpha/100$. Fix the nine natural-number parameters controlling the encodings, widths and clock bounds. There is an $\omega>0$ for which both the machine budget and the private cell budget hold. The admissible team counts at length $n$ run from $1$ to $2^{n^\omega}$. The estimates hold for all sufficiently large $n$, with thresholds allowed to depend on the fixed data. In particular, under the directory and width bounds, the packed cell input fits, its clock is at most $n^{25}$, and the signed sum of the driver's choices equals the cell weight.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalSchedulePrivateBudget.lean#L39

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
-- OAI.Computability.BorderVNP.DiagonalSchedulePrivateBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine
open scoped BigOperators
universe u


theorem exists_machineBudget_with_private {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω ∧
      AdmissibleRange ω (PrivateCellBudgetAt A T B j H R k) := by sorry

end Diagonal

end BorderVNP
end Computability
end OAI

end
