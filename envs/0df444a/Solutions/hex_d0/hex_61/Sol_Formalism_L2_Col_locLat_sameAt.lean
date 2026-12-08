-- Prove2me | solution 1 for Formalism.L2.Col.locLat_sameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:33:57.575553+00:00
-- url     : https://prove2.me/submissions/9c71ff2f-200e-438a-bb8b-a16aa47862ec

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace Formalism.L2.Col
theorem _root_.solution {E : Type} [Field E] [NumberField E] {n : ℕ} (SB : Finset (HeightOneSpectrum (𝓞 E))) {N N' : Submodule (𝓞 E) (Sp E n)}
    (h : ∀ P ∈ SB, localization₂ P.asIdeal N' = localization₂ P.asIdeal N) (e : SB → ℤ) : locLat SB N' e = locLat SB N e := by
  unfold locLat
  exact iInf_congr fun P => by rw [h P.1 P.2]
end Formalism.L2.Col
