-- Prove2me | solution 2 for GroundTheory.ProfCoh.gsMackeyLocalEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:44:54.246101+00:00
-- url     : https://prove2.me/submissions/c2283091-b891-4b4a-b2c2-a9306a033e68

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_36.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeMackey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
universe u
noncomputable section
variable {F L Ω : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω]
  [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois F Ω]
  {S : Set (HeightOneSpectrum (𝓞 F))}
  (hL : ∀ x : L, algebraMap L Ω x ∈ maxUnramifiedOutside F Ω S)
  (ιs : ∀ v : S, Ω →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F))
theorem solution (v : S) (x : galUnramifiedOutside F Ω S)
    (σ : mackeySubgroup (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))
      (gsFinFamily S ιs v).toMonoidHom x)
    (z : AlgebraicClosure ((gsLocalPlace hL ιs v x).1.adicCompletion L)) :
    gsMackeyLocalEquiv hL ιs v x σ z = closureEquivOfAlgHom (gsLocalEmbedding hL ιs v x)
      (σ.1 ((closureEquivOfAlgHom (gsLocalEmbedding hL ιs v x)).symm z)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold gsMackeyLocalEquiv; try unfold closureEquivOfAlgHom; try unfold gsLocalEmbedding; first | rfl | simp_all | ring | omega | grind | aesop)
