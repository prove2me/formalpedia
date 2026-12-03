-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.ytEmbW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T19:03:07.846156+00:00
-- url     : https://prove2.me/submissions/8ed14fcc-78da-47f3-903a-081429dd1a44

import Definitions.hex_ce.hex_71.Def_Formalism_AdmissibleDesigns_YtTargetOf
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
import Definitions.hex_89.hex_e8.Def_Formalism_AdmissibleDesigns_TwistedTargetOfInputs
import Theorems.hex_fa.hex_94.Thm_Formalism_MainNotions_N_K_TBa_embY_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (Formalism.MainNotions.N.RepresentationBoundsCohomology.blk D.R))
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (hE : EmbRW i dc r Dd hw) (hL : LineW i r hw) : YtEmbW i dc r Dd hw := by
  obtain ⟨mA, xs, φ, hφ, heq⟩ := hE
  obtain ⟨x₀, v₀, hv₀, hfix⟩ := hL
  haveI hK : NoZeroSMulDivisors (D.nd.O i) (FractionRing (D.nd.O i)) := by
    first
    | exact inferInstance
    | exact ⟨fun {c x} h => by
        rw [Algebra.smul_def, mul_eq_zero] at h
        exact h.imp_left (fun h' => (map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h')⟩
  haveI hM : NoZeroSMulDivisors (D.nd.O i)
      (Dd.X' → Matrix (Fin D.R.nV) (Fin D.R.nV) (FractionRing (D.nd.O i))) :=
    inferInstanceAs (NoZeroSMulDivisors (D.nd.O i) (Dd.X' → Fin D.R.nV → Fin D.R.nV → FractionRing (D.nd.O i)))
  haveI : NoZeroSMulDivisors (D.nd.O i) ↥Dd.R' :=
    Function.Injective.noZeroSMulDivisors Subtype.val Subtype.val_injective rfl (fun _ _ => rfl)
  have h := embY_of (r := Dd.r) (χ := Dd.χ) (E := Dd.E) (Dw := Dw i dc (idx i dc w)) (eG := eW i dc hw)
    (Ms := MsW i r hw) (xsA := xs) (φA := φ) (hφA := hφ) (heqA := heq) (x₀ := x₀) (v₀ := v₀) (hv₀ := hv₀)
    (hfix := hfix)
  exact ⟨mA + 1, Fin.cons x₀ xs, _, h.1, h.2⟩
end Formalism.MainNotions.N.K.TBa
