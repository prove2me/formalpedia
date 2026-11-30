-- Prove2me | Theorems.hex_04.hex_29.Thm_LateralTheory_EtaleTrace_Cov_germ_agree
-- name    : LateralTheory.EtaleTrace.Cov.germ_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:49.647455+00:00
-- url     : https://prove2.me/theorems/04299cfa-5796-505e-baaa-58b6759412e2
-- title:
--   Cov: germ agree
-- statement:
--   The Cov construction uses the germ agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOnAgreePf.lean#L110-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOnAgreePf.lean#L110-L126

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k : Type} [Field k] {N : ℕ}

theorem LateralTheory.EtaleTrace.Cov.germ_agree {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (w : Fin (N + 1) → X.functionField)
    (U U' : X.Opens) (πU : U.toScheme ⟶ PN k N) (πU' : U'.toScheme ⟶ PN k N)
    (hG : GenOn p w U πU) (hG' : GenOn p w U' πU') (hη : genericPoint X ∈ U) (hη' : genericPoint X ∈ U')
    (W : (PN k N).Opens) (hy : πU ⟨genericPoint X, hη⟩ ∈ W) (hy' : πU' ⟨genericPoint X, hη'⟩ ∈ W) (s : Γ(PN k N, W)) :
    (πU.stalkMap ⟨genericPoint X, hη⟩ ≫ inv (U.ι.stalkMap ⟨genericPoint X, hη⟩)).hom ((PN k N).presheaf.germ W _ hy s) =
    (πU'.stalkMap ⟨genericPoint X, hη'⟩ ≫ inv (U'.ι.stalkMap ⟨genericPoint X, hη'⟩)).hom
      ((PN k N).presheaf.germ W _ hy' s) := by sorry
