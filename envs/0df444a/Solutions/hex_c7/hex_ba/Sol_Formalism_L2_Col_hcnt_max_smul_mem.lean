-- Prove2me | solution 1 for Formalism.L2.Col.hcnt_max_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:59.629005+00:00
-- url     : https://prove2.me/submissions/235bf31d-cca6-4bc2-8aea-494edf91e241

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) {N : Submodule (𝓞 E) (Sp E n)} {r : Ow Q}
    (hr : r ∈ IsLocalRing.maximalIdeal (Ow Q)) {y : Sp E n} (hy : y ∈ atW Q N) :
    r • y ∈ atW Q (Q.asIdeal • N) := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.asIdeal.primeCompl r
  have ha : a ∈ Q.asIdeal := (IsLocalization.AtPrime.mk'_mem_maximal_iff (Ow Q) Q.asIdeal a s).1 hr
  obtain ⟨t, ht, hty⟩ := mem_atW_iff.1 hy
  refine mem_atW_iff.2 ⟨t * s, fun h => (Q.isPrime.mem_or_mem h).elim ht s.2, ?_⟩
  rw [mul_smul, mk'_smul, smul_comm]
  exact Submodule.smul_mem_smul ha hty
end Formalism.L2.Col
