-- Prove2me | solution 1 for Formalism.L2.DIV.colFam3_typesSep3_restrict_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:22:14.720899+00:00
-- url     : https://prove2.me/submissions/fa7508e3-f597-4a62-b14e-570ee65fd3c2

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Theorems.hex_b6.hex_42.Thm_Formalism_L2_DIV_DefFam3_comap_typesSep3_iff
import Theorems.hex_7d.hex_91.Thm_Formalism_L2_DIV_TupF_incl_mu0F
import Theorems.hex_dd.hex_af.Thm_Formalism_L2_DIV_colFam3_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
variable (v0 : InfinitePlace X.K) {TU TC : Finset (Tup X.F X.E X.K S)} (h : TU ⊆ TC)
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
include h
namespace Formalism.L2.DIV
theorem _root_.solution :
    (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).TypesSep3 ↔ (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv).TypesSep3 := by
  rw [colFam3_comap W Ch sel hX v0 h Xg S0 xiVal trIv]
  exact DefFam3.comap_typesSep3_iff (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv) (TupF.incl_mu0F h)
end Formalism.L2.DIV
