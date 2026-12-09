-- Prove2me | Theorems.hex_32.hex_98.Thm_Formalism_L2_Ker_blkDet_br
-- name    : Formalism.L2.Ker.blkDet_br
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T17:59:12.915366+00:00
-- url     : https://prove2.me/theorems/32986cb9-4260-558d-88e7-a31130eb1fe4
-- title:
--   Ker: blk Det br
-- statement:
--   The Ker construction uses the blk Det br property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L333-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L333-L357

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col

theorem Formalism.L2.Ker.blkDet_br {k : Type} [CommRing k] {n r d : ℕ} (hn : n = r + d) (M : ↥(HQ k n r d)) :
    ((blkDet n k (coarse r [d]) 1 M : kˣ) : k) = ((M.1 : Matrix (Fin n) (Fin n) k).submatrix (brI hn) (brI hn)).det := by sorry
