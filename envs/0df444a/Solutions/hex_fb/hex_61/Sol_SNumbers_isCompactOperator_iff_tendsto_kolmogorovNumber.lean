-- Prove2me | solution 1 for SNumbers.isCompactOperator_iff_tendsto_kolmogorovNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T05:55:06.187253+00:00
-- url     : https://prove2.me/submissions/bfdd5e4e-6d25-481d-b8cd-195bbbdb8f8b

module
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_f4.hex_4f.Def_SNumbers_EntropyBounds
public import Definitions.hex_26.hex_db.Def_SNumbers_Uniqueness
public import Definitions.hex_4f.hex_d5.Def_AddOns_Compact
public import Theorems.hex_4b.hex_0c.Thm_SNumbers_tendsto_kolmogorovNumber_of_isCompactOperator
public import Theorems.hex_47.hex_97.Thm_SNumbers_isCompactOperator_of_tendsto_kolmogorovNumber

set_option autoImplicit true
@[expose] public section
public section
universe u
open Filter Topology
open scoped Cardinal
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
namespace SNumbers
theorem _root_.solution [CompleteSpace Y]
    (S : X →L[𝕜] Y) :
    IsCompactOperator S ↔ Tendsto (kolmogorovNumber S) atTop (𝓝 0) :=
  ⟨tendsto_kolmogorovNumber_of_isCompactOperator,
    isCompactOperator_of_tendsto_kolmogorovNumber⟩
end SNumbers
