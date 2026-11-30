-- Prove2me | Theorems.hex_09.hex_0d.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_vLE_ne_zero__2d3688111495
-- name    : P2M_Formalism_MainNotions_G_SymmetricFormBlocks_vLE_ne_zero__2d3688111495
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:49.370387+00:00
-- url     : https://prove2.me/theorems/090d07a4-fec3-50b4-b7e5-cf72886bd5d1
-- title:
--   P2 M Formalism Main Notions G Symmetric Form Blocks v LE ne zero  2d3688111495: P2 M Formalism Main Notions G Symmetric Form Blocks v LE ne zero  2d3688111495
-- statement:
--   The P2 M Formalism Main Notions G Symmetric Form Blocks v LE ne zero  2d3688111495 construction uses the P2 M Formalism Main Notions G Symmetric Form Blocks v LE ne zero  2d3688111495 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH1BaseChange.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH1BaseChange.lean#L14-L18

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_b9.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH1BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
  {V : Type} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem P2M_Formalism_MainNotions_G_SymmetricFormBlocks_vLE_ne_zero__2d3688111495 {κ : KK O} {D : ℝ} (h : vLE p κ D) : κ ≠ 0 := by sorry

alias «Formalism».«MainNotions».«G».«SymmetricFormBlocks».«vLE_ne_zero'» := P2M_Formalism_MainNotions_G_SymmetricFormBlocks_vLE_ne_zero__2d3688111495
