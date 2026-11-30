-- Prove2me | solution 1 for Scott1980.Neighborhood.prodMap_isComputable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:54:56.79914+00:00
-- url     : https://prove2.me/submissions/f90470a5-a9e9-4640-81d2-4b33f6cf63cc

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Theorems.hex_f2.hex_ea.Thm_P2M_Scott1980_Neighborhood_proj__isComputable_fdd94376844f
import Theorems.hex_97.hex_65.Thm_P2M_Scott1980_Neighborhood_proj__isComputable_ddaaf9f62698
import Theorems.hex_29.hex_26.Thm_Scott1980_Neighborhood_paired_isComputable
import Theorems.hex_ae.hex_06.Thm_Scott1980_Neighborhood_comp_isComputable


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
    {P₀ : ComputablePresentation V₀} {P₁ : ComputablePresentation V₁}
    {P₀' : ComputablePresentation V₀'} {P₁' : ComputablePresentation V₁'}
    {f : ApproximableMap V₀ V₀'} {g : ApproximableMap V₁ V₁'}
    (hf : IsComputableMap P₀ P₀' f) (hg : IsComputableMap P₁ P₁' g) :
    IsComputableMap (prodPresentation P₀ P₁) (prodPresentation P₀' P₁') (prodMap f g) := by
  rw [prodMap]
  exact paired_isComputable (comp_isComputable (proj₀_isComputable P₀ P₁) hf)
    (comp_isComputable (proj₁_isComputable P₀ P₁) hg)
end Scott1980.Neighborhood
