-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UK.eq_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:46.178357+00:00
-- url     : https://prove2.me/submissions/06d39064-1f3c-49c5-8679-e985f1b2f9ce

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
import Theorems.hex_a3.hex_9c.Thm_GlobalTheory_LvT_Pts_deco_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.UK
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂)
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n}
  {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {T : ℕ}
namespace GlobalTheory.LvT.Built.UK
theorem _root_.solution (sp : Split A T) (ht : A.Tied T) {b : S.β} {d d' : S.D b} (ho : (sp.off b).r d d')
    (hp : ∀ P, pair ((tAt sp).unif P) _ (ht.ok b d) = pair ((tAt sp).unif P) _ (ht.ok b d')) : d = d' :=
  sp.ext b d d' ho (deco_ext (tAt sp) (ht.ok b d) (ht.ok b d')
    (fun w hw => sp.off_lat b d d' ho w fun P hP => hw ⟨P, hP⟩) hp)
end GlobalTheory.LvT.Built.UK
