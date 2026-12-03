-- Prove2me | solution 2 for Formalism.L2.G.Model.prod_emb_Pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:07:44.215943+00:00
-- url     : https://prove2.me/submissions/c08dfe0c-47ef-4592-a46a-1c0a91bd512d

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Theorems.hex_4d.hex_e2.Thm_Formalism_L2_G_Model_Pol_prod
import Theorems.hex_41.hex_f2.Thm_Formalism_L2_G_Model_emb_Pol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.L2.G.Model
theorem _root_.solution {R : Type} [CommRing R] {k : ℕ} (d : S → ℕ) (P : S → MvPolynomial (Fin k) R)
    (hP : ∀ s, P s ∈ Hd R k (d s)) : ∏ s, embS R s (P s) ∈ Pol R k d := by
  have := Pol_prod Finset.univ (fun s => (Pi.single s (d s) : S → ℕ)) (fun s => embS R s (P s))
    (fun s _ => emb_Pol s (P s) (hP s))
  rwa [Finset.univ_sum_single] at this
end Formalism.L2.G.Model
