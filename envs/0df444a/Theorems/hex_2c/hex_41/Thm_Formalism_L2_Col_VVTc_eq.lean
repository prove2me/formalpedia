-- Prove2me | Theorems.hex_2c.hex_41.Thm_Formalism_L2_Col_VVTc_eq
-- name    : Formalism.L2.Col.VVTc_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:29:22.385228+00:00
-- url     : https://prove2.me/theorems/2c41b81e-7014-58dc-aad2-400068f8376d
-- title:
--   Col: VVTc eq
-- statement:
--   The Col construction uses the VVTc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L266-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L266-L283

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
variable [Nonempty X.Tau]
variable {R : Ranks} (W : Wts X Pr.Word R)
open Classical

theorem Formalism.L2.Col.VVTc_eq (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) :
    VVTc W u w =
      if seenC Pr u w then Finset.univ.filter fun P : {P // P ∈ Pr.vT u} => tauOfC w P.1 ∈ W.tops else ∅ := by sorry
