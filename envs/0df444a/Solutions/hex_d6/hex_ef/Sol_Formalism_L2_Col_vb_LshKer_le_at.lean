-- Prove2me | solution 1 for Formalism.L2.Col.vb_LshKer_le_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:12:05.385179+00:00
-- url     : https://prove2.me/submissions/1865b95c-e5e5-46be-8ebf-0ca3af25565a

import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_d7.hex_87.Def_Formalism_LocalToGlobal_Columns_TiedValBwL
import Theorems.hex_72.hex_5b.Thm_Formalism_L2_Col_vb_exists_smul_mem_L
import Theorems.hex_09.hex_99.Thm_Formalism_L2_Col_Deco_Ok_locP_LshKer_self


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
  {d : Deco E n ST SG} {a : 𝓞 E}
namespace Formalism.L2.Col
theorem _root_.solution (hd : d.Ok) (ha : SepElt ST a) (P : ST) {x : Sp E n} (hx : x ∈ d.LshKer P) :
    ∃ s : 𝓞 E, s ∉ P.1.asIdeal ∧ s • x ∈ d.L ⊔ P.1.asIdeal • d.Lsh := by
  have h1 : x ∈ localization₂ P.1.asIdeal (d.kerAt P) := by
    rw [← hd.locP_LshKer_self ha P]
    exact le_locP _ _ hx
  obtain ⟨s, hs, hsx⟩ := (mem_locP _ _ _).1 h1
  obtain ⟨t, ht, htx⟩ := vb_exists_smul_mem_L hd ha P hsx
  exact ⟨t * s, fun h => (P.1.isPrime.mem_or_mem h).elim ht hs, by
    rw [mul_smul]; exact Submodule.mem_sup_left htx⟩
end Formalism.L2.Col
