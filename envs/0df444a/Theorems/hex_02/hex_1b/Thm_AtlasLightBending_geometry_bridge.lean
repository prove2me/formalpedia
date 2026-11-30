-- Prove2me | Theorems.hex_02.hex_1b.Thm_AtlasLightBending_geometry_bridge
-- name    : AtlasLightBending.geometry_bridge
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-29T17:14:43.614581+00:00
-- url     : https://prove2.me/theorems/021bfd8f-88d5-57d4-823d-04fe9596e566
-- title:
--   Linearizing the connection and Ricci tensor of a static weak field
-- statement:
--   Let $U=m/r$ on the punctured spatial domain and $g_\varepsilon=\eta+\varepsilon h$, where $h_{00}=2U$ and $h_{ij}=2\gamma U\delta_{ij}$. Wherever $r$, $r-2\varepsilon m$, and $r+2\gamma\varepsilon m$ are positive, the metric and inverse are smooth, mutually inverse, and the metric has Lorentzian signature. At zero perturbation the connection, its coordinate derivatives, and the Ricci tensor have the registered first variations. In particular,
--   $$
--   \left.\partial_\varepsilon R_{\mu\nu}[g_\varepsilon]\right|_0=R^{(1)}_{\mu\nu}[h].
--   $$
--   This identifies the tensor entering the vacuum condition with a derivative of the full family.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/Solution.lean, line 19. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem AtlasLightBending.geometry_bridge :
  ∀ m γ : ℝ,
    IsOpen (famDom m γ) ∧
    {x : Pt 4 | ((0 : ℝ), x) ∈ famDom m γ} = Omega ∧
    Omega.Nonempty ∧
    (∀ ε : ℝ, ∀ i j : Fin 4, ∀ x : Pt 4, gFam m γ ε i j x = gFam m γ ε j i x) ∧
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun p : ℝ × Pt 4 => gFam m γ p.1 i j p.2) (famDom m γ)) ∧
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun p : ℝ × Pt 4 => ginvFam m γ p.1 i j p.2) (famDom m γ)) ∧
    (∀ p ∈ famDom m γ,
      metricMatrix (ginvFam m γ p.1) p.2 * metricMatrix (gFam m γ p.1) p.2 = 1 ∧
      metricMatrix (gFam m γ p.1) p.2 * metricMatrix (ginvFam m γ p.1) p.2 = 1) ∧
    (∀ p ∈ famDom m γ, IsLorentzian (metricMatrix (gFam m γ p.1) p.2)) ∧
    gFam m γ 0 = etaM ∧
    ginvFam m γ 0 = etaM ∧
    FamilyData (gFam m γ) (ginvFam m γ) (fun _ => 0) (famDom m γ) ∧
    IsTangent (gFam m γ) (fun _ => 0) (famDom m γ) (hPert m γ) 0 ∧
    (∀ a b c : Fin 4, ∀ x : Pt 4, chr1 m γ a b c x =
      (∑ k : Fin 4, eta 3 a k *
        (pd c (hPert m γ k b) x + pd b (hPert m γ k c) x - pd k (hPert m γ b c) x)) / 2) ∧
    (∀ μ ν : Fin 4, ∀ x : Pt 4,
      ric1 m γ μ ν x = ∑ i : Fin 4, (pd i (chr1 m γ i μ ν) x - pd ν (chr1 m γ i μ i) x)) ∧
    (∀ x ∈ Omega, ∀ a b c : Fin 4,
      HasDerivAt (fun ε => christoffel (gFam m γ ε) (ginvFam m γ ε) a b c x) (chr1 m γ a b c x) 0) ∧
    (∀ x ∈ Omega, ∀ i a b c : Fin 4,
      HasDerivAt (fun ε => pd i (christoffel (gFam m γ ε) (ginvFam m γ ε) a b c) x)
        (pd i (chr1 m γ a b c) x) 0) ∧
    (∀ x ∈ Omega, ∀ μ ν : Fin 4,
      HasDerivAt (fun ε => ricciOf (gFam m γ ε) (ginvFam m γ ε) μ ν x) (ric1 m γ μ ν x) 0) := by sorry
