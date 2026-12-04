-- Prove2me | Theorems.hex_05.hex_8b.Thm_CatalanHashing_Dynamic_ps_wall_occupation
-- name    : CatalanHashing.Dynamic.ps_wall_occupation
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T17:55:25.868335+00:00
-- url     : https://prove2.me/theorems/058b7865-3f99-5a85-b06f-3d9298a8e3ea
-- title:
--   Wall-time occupation of the FSCH processor-sharing queue
-- statement:
--   For fixed hash coordinates and positive integer job sizes with total length less than the table size, the fraction of wall time with more than k active jobs is the sum of each job’s service fraction above k, weighted by its length divided by the table size.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, Appendix B, proof of Lemma B.5. https://arxiv.org/html/2611.05235v1#A2

import Definitions.hex_98.hex_6f.Def_CatalanHashing_Dynamic_ServicePopulation
import Definitions.hex_03.hex_f6.Def_CatalanHashing_Dynamic_ProcessorSharingLine
import Definitions.hex_3f.hex_38.Def_CatalanHashing_Dynamic_PSService

open MeasureTheory
open scoped ENNReal Classical

namespace CatalanHashing.Dynamic

theorem ps_wall_occupation (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (L : ι → ℕ) (pos : ∀ i, 1 ≤ L i) (room : (∑ i, L i) < m) (h : ι → unitInterval) (k : ℕ) :
    (let cut := FairSojourn.lapStart m L (fun i => canonical m (h i))
    let a := fun i => FairSojourn.arrival cut (h i)
    let d := ProcessorSharingLine.lineDepartures (fun i => (L i : ℝ)) a
    ∫⁻ u : unitInterval, if k < (PSService.active a d ((u : ℝ) * m)).card then (1 : ℝ≥0∞) else 0) =
    ∑ i, ENNReal.ofReal ((L i : ℝ) / m) * FairSojourn.serviceTail L (FairSojourn.finishTags m L h) i k := by sorry

end CatalanHashing.Dynamic
