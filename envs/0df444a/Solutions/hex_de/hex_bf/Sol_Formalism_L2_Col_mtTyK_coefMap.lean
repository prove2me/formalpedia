-- Prove2me | solution 1 for Formalism.L2.Col.mtTyK_coefMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:56:49.205785+00:00
-- url     : https://prove2.me/submissions/6eb1537e-02ac-4746-a924-839ce8f177bc

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
import Theorems.hex_bb.hex_4a.Thm_Formalism_L2_Col_coefMap_comp_inv
import Theorems.hex_98.hex_c7.Thm_Formalism_L2_Col_lamK_coefMap
import Theorems.hex_e2.hex_e7.Thm_Formalism_L2_Col_chiAt_coefMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
section TupMap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {K L : Type} [Field K] [Field L]
  (ι : K →+* L)
end TupMap
section LevMap
variable {K L : Type} [Field K] [Field L] (ι : K →+* L)
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end LevMap
section LevChars
variable {K L : Type} [Field K] [Field L] (ι : K →+* L) {κ : Type} [CommRing κ] {n : ℕ}
end LevChars
section Ext
variable (X : Fields) (L : Type) [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L)
variable {X L ι}
variable {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
private theorem lamK_comp_units_map {κ K₀ L₀ : Type} [CommRing κ] [Field K₀] [Field L₀] (φ : K₀ →+* L₀)
    (χ : ℕ → κˣ →* K₀ˣ) (χ' : ℕ → κˣ →* L₀ˣ) (h : ∀ s, χ' s = (Units.map φ.toMonoidHom).comp (χ s)) {n : ℕ} (r : ℕ)
    (bl : List ℕ) : lamK χ' n r bl = (Units.map φ.toMonoidHom).comp (lamK χ n r bl) := by
  have hχ : χ' = fun s => (Units.map φ.toMonoidHom).comp (χ s) := funext h
  subst hχ
  exact lamK_coefMap φ χ r bl
variable (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
end Ext
end Formalism.L2.Col
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (X : Fields) (L : Type) [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L)
variable {X L ι}
variable {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
set_option maxHeartbeats 800000
namespace Formalism.L2.Col
theorem _root_.solution (j : ℕ) : mtTyK (R := R) (Ch.coefMap (L := L) (ι := ι)) j = (mtTyK Ch j).coefMap ι := by
  funext w
  exact congrArg (Lev.mk _) (lamK_comp_units_map ι (fun _ => (chiAt Ch w (j - 1))⁻¹)
    (fun _ => (chiAt (Ch.coefMap (L := L) (ι := ι)) w (j - 1))⁻¹)
    (fun _ => (congrArg (fun f => f⁻¹) (chiAt_coefMap Ch w (j - 1))).trans (coefMap_comp_inv ι _)) _ _)
end Formalism.L2.Col
