-- Prove2me | Theorems.hex_3f.hex_ab.Thm_OAI_Computability_BorderVNP_Diagonal_exists_signed_seed_schedule
-- name    : OAI.Computability.BorderVNP.Diagonal.exists_signed_seed_schedule
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T20:39:56.665478+00:00
-- url     : https://prove2.me/theorems/3fab7d49-220a-5c4a-b8e2-f524e6550cf6
-- title:
--   A fixed schedule supplies signed seed circuits and processor time over a field
-- statement:
--   Let $G$ be a paid identity in nonzero dimension over a field $F$ of characteristic $q$, with positive shortening parameter. Fix a scalar map $K\to F$ and a minimum block width. A fixed cube and a site schedule can be chosen before any advice or reader. For every choice of epoch and machine parameters and every positive cap, a joint schedule with growth exponent below the cap works for every cut and every polynomially bounded advice function. At all sufficiently large lengths it gives the length and receipt budgets, a signed seed, private cell and call bounds, tally inputs and signed sites. Its five time allocations together fit the processor clock.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalSignedSeedSchedule.lean#L68

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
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
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.DiagonalSignedSeedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing TeamScales RoutingISA PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)


theorem exists_signed_seed_schedule (φ : K →+* F) (q : ℕ) (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost : ℕ, ∃ A₀ a₀ B₀ b₀ J₀ j₀ : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      ∀ (cut : ℕ) (f : ℕ → ℕ), PolynomiallyBounded f → ∀ c t : ℕ, ∀ᶠ n : ℕ in atTop,
        let r := stretch b.ρ n
        let time := scales.signedWindows phaseDegree routeK fixed finishCost readerCost n r
        LengthBudget b cut n ∧ selectedReceiptAt.{0,1} S scales C p n r ∧
        SignedSeedAt G scales hm header Q A₀ a₀ B₀ b₀ J₀ j₀ n r ∧ PrivateCellBudgetAt A T B j H R k n r ∧
        SparseExterior.PrivateCallsAt A T B j H R k n r ∧
        ReaderTallyInputsAt cube b n ∧ SignedSitesAt G cube b φ q f c t n ∧
        time.core+time.before+time.argumentsCalls+time.finish+time.reader ≤ ticks ((scales.τ:ℝ)/5) r n := by sorry

end Diagonal

end BorderVNP
end Computability
end OAI

end
