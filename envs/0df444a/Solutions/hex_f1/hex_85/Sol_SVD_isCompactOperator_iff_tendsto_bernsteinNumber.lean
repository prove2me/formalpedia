-- Prove2me | solution 1 for SVD.isCompactOperator_iff_tendsto_bernsteinNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T05:55:36.864214+00:00
-- url     : https://prove2.me/submissions/830ad7e8-5d0c-4845-bd74-da0c0baaa313

module
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_f4.hex_4f.Def_SNumbers_EntropyBounds
public import Definitions.hex_26.hex_db.Def_SNumbers_Uniqueness
public import Definitions.hex_4f.hex_d5.Def_AddOns_Compact
public import Theorems.hex_4f.hex_39.Thm_SVD_isCompactOperator_iff_tendsto_sn
public import Theorems.hex_6d.hex_f6.Thm_SNumbers_isSNumberSequence_bernsteinNumber


set_option autoImplicit true
@[expose] public section
public section
universe u
open Filter Topology
open scoped Cardinal
open SVD
variable {𝕜 : Type u} [RCLike 𝕜]
variable {H₁ H₂ : Type u}
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
namespace SVD
theorem _root_.solution (S : H₁ →L[𝕜] H₂) :
    IsCompactOperator S ↔ Tendsto (SNumbers.bernsteinNumber S) atTop (𝓝 0) :=
  isCompactOperator_iff_tendsto_sn SNumbers.isSNumberSequence_bernsteinNumber S
end SVD
