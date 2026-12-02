-- Prove2me | Theorems.hex_0e.hex_6e.Thm_LateralTheory_E_TruncationKernel_fgt_injective_of_pull_surjective
-- name    : LateralTheory.E.TruncationKernel.fgt_injective_of_pull_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:55.462568+00:00
-- url     : https://prove2.me/theorems/0e6efb46-3147-5934-8143-8158709d544b
-- title:
--   Truncation Kernel: fgt injective of pull surjective
-- statement:
--   The Truncation Kernel construction uses the fgt injective of pull surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncKerPf.lean#L42-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncKerPf.lean#L42-L81

import Definitions.hex_c2.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_KerLocPf
import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.TruncationKernel

theorem LateralTheory.E.TruncationKernel.fgt_injective_of_pull_surjective : ∀ (R : Type) [CommRing R] (F : Shv R) {U E : Spc} (f : U ⟶ E) (n : ℤ),
  (∀ m : ℤ, m + 1 = n → Function.Surjective (pull R f F m)) → Function.Injective (fgt R f F n) := by sorry
