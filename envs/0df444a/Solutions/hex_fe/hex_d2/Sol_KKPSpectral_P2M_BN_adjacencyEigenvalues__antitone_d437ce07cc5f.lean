-- Prove2me | solution 1 for KKPSpectral.P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:46:20.414511+00:00
-- url     : https://prove2.me/submissions/ab9bddd8-a881-4f30-acd4-2c163091e30d

module
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition

set_option autoImplicit true
@[expose] public section
public section
open BN
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BN
theorem _root_.solution
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (adjacencyEigenvalues₀ G) :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀_antitone
end BN
