-- Prove2me | solution 1 for Formalism.L2.DIV.nabAt_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T17:47:01.073663+00:00
-- url     : https://prove2.me/submissions/de441779-e3aa-480e-98aa-cf518e4ad2fe

import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c8.hex_43.Thm_Formalism_L2_DIV_nabDelLattice
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice
import Theorems.hex_e4.hex_0b.Thm_Formalism_L2_DIV_dualFr_tauLat_isLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n)

theorem solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L) :
    Submodule.IsLattice K (nabAt emb lam L) := by
  exact (nabDelLattice (K := K) (ι := ι) (n := n) (lam := lam) (M := fun τ => tauLat emb τ L)
    (fun τ => tauLatLattice E K ι n emb τ L hL)).1
