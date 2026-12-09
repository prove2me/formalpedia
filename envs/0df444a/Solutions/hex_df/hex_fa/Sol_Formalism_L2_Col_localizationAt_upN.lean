-- Prove2me | solution 1 for Formalism.L2.Col.localizationAt_upN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T17:37:17.847612+00:00
-- url     : https://prove2.me/submissions/74c6d9d4-46c8-4ae4-87f4-9f127c336f12

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Theorems.hex_b6.hex_bb.Thm_Formalism_L2_Col_localizationAt_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} (hlat : Submodule.IsLattice E N) (huni : IsUnimodular (hStd E n) N)
    (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) {x : Sp E n} (hx : x ∈ N) :
    localization₂ P.asIdeal (upN P.asIdeal N x) = localization₂ P.asIdeal (upA P.asIdeal N x) := by
  obtain ⟨-, -, -, h4, h5⟩ := upN_spec hlat huni P hne hx
  obtain ⟨e, he, heP⟩ := exists_mem_notMem (P := conjPrime₂ P) (Q := P) hne
  exact le_antisymm (localizationAt_mono P h4) (localization_le_of_smul_mem heP fun y hy => h5 (Submodule.smul_mem_smul he hy))
end Formalism.L2.Col
