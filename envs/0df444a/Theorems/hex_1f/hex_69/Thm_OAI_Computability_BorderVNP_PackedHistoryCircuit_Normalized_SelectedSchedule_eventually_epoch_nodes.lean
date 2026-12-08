-- Prove2me | Theorems.hex_1f.hex_69.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SelectedSchedule_eventually_epoch_nodes
-- name    : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.eventually_epoch_nodes
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T19:01:17.823676+00:00
-- url     : https://prove2.me/theorems/1f69d15d-62bf-5726-a557-9c935dcb70bf
-- title:
--   Uniform circuit bounds for every round of a shortening epoch
-- statement:
--   Let $S$ be a site schedule for a paid crossing identity over a field, with positive dimension and shortening parameter. Fix admissible epoch scales for $S$. There are constants $C,p$ such that, for all sufficiently large $n$, every $r\ge1$, every epoch before the prescribed cutoff and every choice of port labels and widths, one can choose a circuit for each round. Each circuit satisfies the source template's execution guarantee for inputs of total width at most $(2nr)^2$ per child.
--
--   Write $k$ for the fan-in, $V$ for the initial number of sites and $L$ for the logarithmic width parameter. The circuits use words of width $60L$. In each round the circuit size, plus $2k+4$ and the number of count bits, is at most $CL^p$ times the volume of the parallel input shape at $V$.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedSelectedEpochNodeFrames.lean#L65

import Definitions.hex_0c.hex_29.Def_BorderChosen433D03

-- OAI.Computability.BorderVNP.PackedSelectedEpochNodeFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.Frame Epoch Shortening Shortening.Adaptive Shortening.PublicDenseReceipt
open Packing PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)


theorem eventually_epoch_nodes (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ t < epochs scales.τ n, ∀ {P : Type} {bits : P → ℕ},
        let high := S.high (EnrichedOuter.offset S start t)
        let V := fun j => (before S start t j).sites
        let E := fun j => (before S start t j).edges
        let w := 60*logWidth r n
        ∃ nodes : ∀ i : Fin S.rounds, S.source.Node S.last high V E w S.fanIn i,
          (∀ i, SourceTemplate.NodeRun.{u,v} (P := Port S.fanIn P i.val) (bits := width bits S.fanIn i.val)
            (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn
            (S.source.catalog (i.val+1)) ((2*n*r)^2) (nodes i)) ∧
          ∀ i, (nodes i).size+(2*S.fanIn+4)+Fintype.card (Words
            (Seed (S.source.pattern i).bins (S.source.asPath.depth S.last high (i.val+1))) e.count w) ≤
            rowWork C (CoverScale.sites (Cube D) start) (logWidth r n) p
              ((before S start t i).parallel S.fanIn) := by sorry

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
