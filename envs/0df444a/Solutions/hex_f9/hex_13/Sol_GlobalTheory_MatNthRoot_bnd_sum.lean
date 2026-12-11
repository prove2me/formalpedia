-- Prove2me | solution 1 for GlobalTheory.MatNthRoot.bnd_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T04:58:55.527636+00:00
-- url     : https://prove2.me/submissions/129c6fdb-9a67-45de-a007-8fbf73a67e8a

import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_b9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MatNthRoot
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {N : ℕ}
variable {r s : WithZero (Multiplicative ℤ)} {X Y : Matrix (Fin N) (Fin N) (P.adicCompletion E)}
namespace GlobalTheory.MatNthRoot
theorem _root_.solution {ι : Type} (t : Finset ι) (f : ι → Matrix (Fin N) (Fin N) (P.adicCompletion E))
    (h : ∀ k ∈ t, Bnd r (f k)) : Bnd r (∑ k ∈ t, f k) := fun i j => by
  rw [Matrix.sum_apply]; exact Valuation.map_sum_le _ fun k hk => h k hk i j
end GlobalTheory.MatNthRoot
