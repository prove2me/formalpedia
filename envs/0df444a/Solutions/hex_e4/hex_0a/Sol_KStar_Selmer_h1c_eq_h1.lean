-- Prove2me | solution 1 for KStar.Selmer.h1c_eq_h1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:21.147099+00:00
-- url     : https://prove2.me/submissions/1e547db8-0696-4f31-8f5a-c0efdb162448

import Mathlib
import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
import Theorems.hex_8f.hex_df.Thm_KStar_Selmer_coefMap_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [CommRing R] {m n m' n' : Type*}
namespace KStar.Selmer
theorem _root_.solution [Fintype n] (Φ : Matrix m n R) : H1c Φ R = H1 Φ := by
  rw [H1c, H1, coefMap_self]
end KStar.Selmer
