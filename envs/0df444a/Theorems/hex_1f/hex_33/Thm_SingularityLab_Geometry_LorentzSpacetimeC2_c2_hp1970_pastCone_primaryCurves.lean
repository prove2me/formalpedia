-- Prove2me | Theorems.hex_1f.hex_33.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_c2_hp1970_pastCone_primaryCurves
-- name    : SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_pastCone_primaryCurves
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T02:33:40.894142+00:00
-- url     : https://prove2.me/theorems/1f337633-eec3-5195-b535-08af58358fbe
-- title:
--   All-frame reconverging past light cone branch: a finite affine endpoint
-- statement:
--   Assume connectedness, dimension four, chronology in the actual primary Hawking–Penrose curve class, the original unit-timelike Ricci condition `C2HPUnitTimelikeRicci`, and actual double-antisymmetrized causal genericity `C2HPCausalGenericAntisym` along every maximal affine causal geodesic. The formal definitions retain their source sign conventions, frames and same-spacetime requirements.
--
--   Suppose there is a point $p$ with `C2PastConeAreaReconvergenceAllFrames p`. The exact hypothesis quantifies over all relevant future-directed causal null initial vectors and every legal physical frame for their negatives; the associated generators run into the past. This is the actual all-generator area condition, not a selected generator or frame.
--
--   The conclusion is an actual maximal affine causal geodesic $G$ on its own domain $D$ and a finite real number $T$ such that
--   $$ (\sup D=T\;\land\;\forall t\in D,\ t<T)\quad\text{or}\quad(\inf D=T\;\land\;\forall t\in D,\ T<t). $$
--   Thus the finite endpoint is not attained in $D$. The statement retains $D$ and both endpoint directions. It does not require $D=\mathbb R$ or assert a necessarily future endpoint.
--
--   The underlying carrier has the source's smooth atlas, is Hausdorff and second-countable, and is modeled on a finite-dimensional real normed space. The Lorentz metric has the actual C² regularity encoded by `LorentzSpacetimeC2`; these are not arbitrary proposition-valued replacement assumptions.
--
--   This platform item supplies the exact source theorem statement with its actual, separately published definition context. The original source proof is retained in the frozen project; its full platform proof transplant is separate. Open/Proved status on the platform must be read independently of statement confirmation.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2HP1970PrimaryCurves.lean, SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_pastCone_primaryCurves, lines 113–122. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2HP1970PrimaryCurves.lean#L113-L122. The exact source-backed statement and complete accepted proof are published on the platform.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2HP1970PrimaryCurves.lean#L113-L122 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_cd.hex_3f.Def_SingularityLab_C2Context_Geometry_C2HPCurveEndpointDictionary
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_71.hex_f5.Def_SingularityLab_C2Context_Geometry_C2HPGenericAntisym
import Definitions.hex_fd.hex_3d.Def_SingularityLab_C2Context_Geometry_C2HPUnitRicci
import Definitions.hex_e4.hex_a5.Def_SingularityLab_C2Context_Geometry_C2PointConeFrameInvariant
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
open Set Filter Topology
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

theorem SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_pastCone_primaryCurves
    {p : X} (hrec : S.C2PastConeAreaReconvergenceAllFrames p)
    (hconn : ConnectedSpace X) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2HPIsChronological) (hRic : S.C2HPUnitTimelikeRicci)
    (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) := by sorry
